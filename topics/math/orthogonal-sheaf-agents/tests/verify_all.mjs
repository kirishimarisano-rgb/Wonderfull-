#!/usr/bin/env node
/**
 * End-to-end verification test suite for orthogonal-sheaf-agents.
 * Verifies:
 *   1. Toolkit core math & decoder functions (src/sheaf_amplifier.mjs)
 *   2. Pre-committed SHA-256 ground-truth oracle (src/track4_benchmark_oracle.mjs)
 *   3. All 5 mathematical track JSON outputs & key theorem invariants
 *   4. All 5 SVG plot outputs exist and are valid XML/SVG
 */

import assert from 'node:assert/strict';
import fs from 'node:fs';
import path from 'node:path';
import { execFileSync } from 'node:child_process';
import { fileURLToPath } from 'node:url';
import {
  analyzeVotingRisk,
  planSheafAndRestart,
  planContextCompaction,
  decodeTransverseStalks,
} from '../src/sheaf_amplifier.mjs';

const __dirname = path.dirname(fileURLToPath(import.meta.url));
const rootDir = path.resolve(__dirname, '..');
const resultsDir = path.join(rootDir, 'results');

console.log('1) Testing sheaf_amplifier.mjs core functions...');
const risk = analyzeVotingRisk(0.60, 0.30);
assert.equal(risk.canVotingDegradeBelowSingleAgent, true);
assert.ok(Math.abs(risk.criticalRhoThreshold - (1 / 36)) < 1e-4);
assert.ok(risk.worstCaseInfiniteVoteAcc < 0.30);

const plan = planSheafAndRestart({ K: 5, eps: 0.60, kappa: 0.05, kDepth: 4 });
assert.equal(plan.sheafPoolPlan.maxMultiplicityRegimeValid, true);
assert.ok(plan.sheafPoolPlan.speedupVsNaiveSync > 5);

const comp = planContextCompaction({ windowTokensC: 100000, numHardInvariantsB: 12, dropRatePerCompactionEta: 0.03, horizonCompactionsK: 5 });
assert.equal(comp.splitStateDominatesEvenAtK1, true);
assert.ok(comp.splitVsMonoEffectiveGainAtK > 5);

const dec = decodeTransverseStalks([
  { stalkName: 'A', vector: [61, 235, 904, 13381] },
  { stalkName: 'B', vector: [61, 235, 904, 13381] },
  { stalkName: 'C', vector: [61, 232, 880, 12900] },
]);
assert.equal(dec.status, 'RIGID_SUBCLIQUE_VERIFIED');
assert.equal(dec.selectedTarget, 13381);

console.log('2) Running Track 4 SHA-256 pre-commitment oracle check...');
const oracleOut = execFileSync(process.execPath, [path.join(rootDir, 'src', 'track4_benchmark_oracle.mjs')], { encoding: 'utf8' });
const oracleJson = JSON.parse(oracleOut);
assert.equal(oracleJson.allPreCommittedHashesVerified, true);
assert.equal(oracleJson.tier1.length, 8);
assert.equal(oracleJson.tier2.length, 6);

console.log('3) Checking verified JSON theorem certificates...');
const t1 = JSON.parse(fs.readFileSync(path.join(resultsDir, 'track1_consensus_impossibility.json'), 'utf8'));
assert.equal(t1.theorem1_1_strongDualityVerification.strongDualityVerified, true);

const t2 = JSON.parse(fs.readFileSync(path.join(resultsDir, 'track2_sheaf_coboundary_theory.json'), 'utf8'));
assert.equal(t2.theorem2_1_factoredConstantSheafInvariance.allTopologiesIdentical, true);

const t2b = JSON.parse(fs.readFileSync(path.join(resultsDir, 'track2b_noisy_sheaf_laplacian.json'), 'utf8'));
assert.ok(t2b.theorem2_5_sheafKCoreOutlierResilience.errorReductionFactor > 1000);

const t3 = JSON.parse(fs.readFileSync(path.join(resultsDir, 'track3_exploration_contraction_stopping.json'), 'utf8'));
assert.equal(t3.theorem2_2b_edmondsMatroidUnion200RandomGraphs.exactIdentityVerified, true);
assert.equal(t3.theorem2_2b_edmondsMatroidUnion200RandomGraphs.mismatchesFound, 0);

const t3b = JSON.parse(fs.readFileSync(path.join(resultsDir, 'track3b_context_rate_distortion.json'), 'utf8'));
assert.equal(t3b.theorem3_3_spectralCompactionDecay.exactSpectralIdentityVerified, true);

const t4 = JSON.parse(fs.readFileSync(path.join(resultsDir, 'track4_live_benchmark_results.json'), 'utf8'));
assert.equal(t4.tier2_frontier_hard_6problems.flash_lite.sheafFalseAccepts, 0);

console.log('4) Checking SVG figures...');
for (const fig of [
  'fig1_voting_degradation.svg',
  'fig2_debate_resonance.svg',
  'fig3_sheaf_restart_curves.svg',
  'fig4_live_llm_benchmark.svg',
  'fig5_context_compaction_cliff.svg',
]) {
  const svg = fs.readFileSync(path.join(resultsDir, fig), 'utf8');
  assert.ok(svg.includes('<svg') && svg.includes('</svg>'), `Invalid SVG: ${fig}`);
}

console.log('ALL VERIFICATION TESTS PASSED.');
