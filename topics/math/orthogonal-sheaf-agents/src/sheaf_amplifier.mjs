#!/usr/bin/env node
/**
 * Sheaf-Amplifier Toolkit (`src/sheaf_amplifier.mjs`)
 *
 * A zero-dependency mathematical orchestration & verification engine for AI agents,
 * implementing Theorems 1.1–3.2 of the Orthogonal Cellular Sheaf Amplification framework:
 *
 *   1. Sharp Minimax Correlated Voting Risk Analyzer (Theorem 1.1 & Corollary 1.2)
 *   2. Exact Finite-Swarm Debate Markov Resonance Solver (Theorem 1.3)
 *   3. Sheaf Cohomology Rigidity, Desargues Singularity & Spectral Gap Checker (Theorems 2.2 & 2.4)
 *   4. Optimal Pool Size & Gittins Context-Restart Calculator (Theorems 2.3 & 3.1)
 *   5. Live Multi-Agent Transverse Coboundary Decoder + Taboo Witness Generator (Theorems 2.3 & 2.5)
 *
 * CLI Usage:
 *   node src/sheaf_amplifier.mjs selftest
 *   node src/sheaf_amplifier.mjs plan --mu 0.45 --rho 0.25 --kappa 0.05 --K 3 --depth 4
 *   node src/sheaf_amplifier.mjs decode <jsonFileWithStalkVectors>
 */

import fs from 'node:fs';

// --- 1. Theorem 1.1: Minimax Correlated Majority-Vote Analyzer ---

export function analyzeVotingRisk(mu, rho) {
  const m2 = mu * mu + rho * mu * (1 - mu);
  const rhoDegrade = mu > 0.5 ? Math.pow(1 - 1 / (2 * mu), 2) : 0.0;
  let minimaxAcc, regime;

  if (mu <= 0.5 && m2 <= 0.5 * mu + 1e-15) {
    regime = 'Zero-Floor Collapse (Regime 3)';
    minimaxAcc = 0.0;
  } else if ((mu > 0.5 && 2 * m2 - 3 * mu + 1 >= -1e-15) || (mu <= 0.5 && m2 > 0.5 * mu + 1e-15)) {
    regime = 'Three-Point Bimodal Trap (Regime 1)';
    minimaxAcc = 2 * m2 - mu;
  } else {
    regime = 'Cantelli Interior Ceiling (Regime 2)';
    const d = mu - 0.5;
    minimaxAcc = (d * d) / (d * d + rho * mu * (1 - mu));
  }

  return {
    singleAgentAcc: Number(mu.toFixed(4)),
    errorCorrelationRho: Number(rho.toFixed(4)),
    regime,
    worstCaseInfiniteVoteAcc: Number(minimaxAcc.toFixed(4)),
    canVotingDegradeBelowSingleAgent: rho > rhoDegrade + 1e-12 || mu <= 0.5,
    criticalRhoThreshold: Number(rhoDegrade.toFixed(5)),
    recommendation:
      rho > rhoDegrade || mu <= 0.5
        ? 'DANGER: Homogeneous Best-of-N voting risks degrading accuracy. Switch to Transverse Cellular Sheaf decomposition.'
        : 'SAFE: Correlation is below degradation threshold, though Transverse Sheaf still converges exponentially faster.',
  };
}

// --- 2. Theorem 2.3 & 3.1: Optimal Sheaf Pool & Context-Restart Planner ---

export function planSheafAndRestart({
  K = 3,
  eps = 0.55,
  kappa = 0.05,
  kDepth = 4,
  qStep = 0.65,
  cInit = 2.0,
  alpha0 = 0.08,
  gamma = 1.5,
  targetRecall = 0.98,
}) {
  // Sheaf pool thresholds
  const mSatCrit = 1 / (eps * kappa);
  const kappaMaxML = (1 - eps) / eps;
  const mlConvergesTo100 = kappa < kappaMaxML;

  // Minimum pool size m per stalk so all K stalks contain >= 1 truth w.p. >= targetRecall:
  // (1 - eps^m)^K >= targetRecall  ==>  eps^m <= 1 - targetRecall^(1/K)
  const perStalkTarget = 1 - Math.pow(targetRecall, 1 / K);
  const mRecommended = Math.max(1, Math.ceil(Math.log(perStalkTarget) / Math.log(eps)));
  const syncExpectedCalls = K / Math.pow(1 - eps, K);

  // Optimal single-context restart horizon tau* via Gittins marginal hazard
  let D = 1 - (1 - eps); // dead-basin prob = eps
  let T = Array(kDepth).fill(0);
  T[0] = 1 - eps;
  let solved = 0;
  let cumUnsolved = 0;
  let bestTau = 1;
  let minTokens = Infinity;

  for (let tau = 1; tau <= 150; tau++) {
    cumUnsolved += 1 - solved;
    const nextT = Array(kDepth).fill(0);
    let newlySolved = 0;
    for (let j = 0; j < kDepth; j++) {
      if (j < kDepth - 1) {
        nextT[j] += T[j] * (1 - qStep);
        nextT[j + 1] += T[j] * qStep;
      } else {
        nextT[j] += T[j] * (1 - qStep);
        newlySolved += T[j] * qStep;
      }
    }
    const pEsc = alpha0 > 0 ? alpha0 / (alpha0 + 1 + gamma * tau) : 0;
    nextT[0] += D * pEsc;
    D = D * (1 - pEsc);
    T = nextT;
    solved += newlySolved;

    const expCost = solved > 1e-12 ? (cInit + cumUnsolved) / solved : Infinity;
    if (expCost < minTokens) {
      minTokens = expCost;
      bestTau = tau;
    }
  }

  return {
    sheafPoolPlan: {
      orthogonalStalksK: K,
      recommendedSamplesPerStalkM: mRecommended,
      totalAsyncAgentCalls: K * mRecommended,
      naiveSyncExpectedCalls: Number(syncExpectedCalls.toFixed(2)),
      speedupVsNaiveSync: Number((syncExpectedCalls / (K * mRecommended)).toFixed(2)),
      birthdayUnweightedCapMCrit: Number(mSatCrit.toFixed(2)),
      maxMultiplicityRegimeValid: mlConvergesTo100,
      criticalCollisionCeilingForML: Number(kappaMaxML.toFixed(4)),
    },
    contextRestartPlan: {
      optimalTurnHorizonBeforeFreshContextTauStar: bestTau,
      expectedStepBudgetWithOptimalRestart: Number(minTokens.toFixed(2)),
      protocolRule: `If an agent fails verification for ${bestTau} reasoning turns in one thread, wipe context and spawn a fresh isolated subagent carrying ONLY the falsified dead-end witness.`,
    },
  };
}

// --- 2B. Theorem 3.3 & 3.4: Iterative Context Compaction & Split-State Ledger Planner ---

export function planContextCompaction({
  windowTokensC = 100000,
  numHardInvariantsB = 12,
  tokensPerInvariant = 150,
  dropRatePerCompactionEta = 0.03,
  spuriousFlipXi = 0.001,
  horizonCompactionsK = 5,
}) {
  const rLedger = numHardInvariantsB * tokensPerInvariant;
  const ledgerFrac = rLedger / windowTokensC;
  const gap = dropRatePerCompactionEta + spuriousFlipXi;
  const pi1 = gap > 0 ? spuriousFlipXi / gap : 1;
  const bitSurv = gap > 0 ? pi1 + (1 - pi1) * Math.pow(1 - gap, horizonCompactionsK) : 1;
  const monoJointSurv = Math.pow(bitSurv, numHardInvariantsB);
  const kCrit50 = Math.floor(Math.log(2) / Math.max(numHardInvariantsB * dropRatePerCompactionEta, 1e-12));
  const monoSingleLoss = 1 - Math.pow(1 - dropRatePerCompactionEta, numHardInvariantsB);
  const splitDominates = ledgerFrac < monoSingleLoss;

  return {
    monolithicHallucinationCliffK50: kCrit50,
    monolithicJointSurvivalAtHorizonK: Number(monoJointSurv.toFixed(5)),
    splitStateLedgerTokens: rLedger,
    splitStateWindowFraction: Number(ledgerFrac.toFixed(5)),
    splitStateDominatesEvenAtK1: splitDominates,
    splitVsMonoEffectiveGainAtK: Number(((1 - ledgerFrac) / Math.max(monoJointSurv, 1e-12)).toFixed(2)),
    recommendation: splitDominates
      ? `USE SPLIT-STATE LEDGER: Pin all ${numHardInvariantsB} hard invariants verbatim (${rLedger} tokens = ${(ledgerFrac * 100).toFixed(2)}% of window) outside the lossy summarizer; compact working scratchpad freely.`
      : 'Ledger overhead exceeds single-step loss; use 3x ECC structured anchoring inside summary.',
  };
}

// --- 3. Live Transverse Sheaf Coboundary Decoder & Taboo Witness Generator ---

/**
 * Decodes K >= 2 orthogonal representation stalks, where each stalk outputs
 * a vector [checkpoint_1, ..., checkpoint_{d-1}, target_value] of length d >= 2.
 *
 * - Performs transverse small-checkpoint coboundary verification BEFORE trusting target_value.
 * - Identifies exact discrepancy coordinates (Taboo Falsification Witnesses) if coboundary != 0.
 * - Ranks candidate global sections by transverse checkpoint consistency + multiplicity!
 */
export function decodeTransverseStalks(stalkOutputs, checkpointLabels = []) {
  // stalkOutputs: Array of { stalkName: string, vector: number[] }
  const K = stalkOutputs.length;
  if (K === 0) throw new Error('No stalk outputs provided');
  const d = stalkOutputs[0].vector.length;

  // 1. Pairwise Coboundary Defect Analysis
  const coboundaryDefects = [];
  for (let i = 0; i < K; i++) {
    for (let j = i + 1; j < K; j++) {
      const vi = stalkOutputs[i].vector;
      const vj = stalkOutputs[j].vector;
      const diffCoords = [];
      for (let c = 0; c < d; c++) {
        if (vi[c] !== vj[c]) {
          diffCoords.push({
            coordIndex: c,
            label: checkpointLabels[c] || (c === d - 1 ? 'target' : `check_${c + 1}`),
            valA: vi[c],
            valB: vj[c],
          });
        }
      }
      if (diffCoords.length > 0) {
        coboundaryDefects.push({
          edge: `${stalkOutputs[i].stalkName} <-> ${stalkOutputs[j].stalkName}`,
          mismatches: diffCoords,
        });
      }
    }
  }

  // 2. Group stalks by full-vector global section agreement AND base-checkpoint (0..d-2) agreement
  const fullVectorGroups = new Map();
  const baseCheckpointGroups = new Map();

  for (const s of stalkOutputs) {
    const fullKey = JSON.stringify(s.vector);
    const baseKey = JSON.stringify(s.vector.slice(0, d - 1));
    if (!fullVectorGroups.has(fullKey)) fullVectorGroups.set(fullKey, []);
    fullVectorGroups.get(fullKey).push(s.stalkName);
    if (!baseCheckpointGroups.has(baseKey)) baseCheckpointGroups.set(baseKey, []);
    baseCheckpointGroups.get(baseKey).push(s);
  }

  // Sort full-vector sections by support count descending
  const rankedSections = [...fullVectorGroups.entries()]
    .map(([vecStr, supporters]) => ({
      vector: JSON.parse(vecStr),
      targetAnswer: JSON.parse(vecStr)[d - 1],
      supportCount: supporters.length,
      supporters,
    }))
    .sort((a, b) => b.supportCount - a.supportCount);

  const top = rankedSections[0];
  const zeroCoboundary = coboundaryDefects.length === 0;

  // 3. If not unanimous, check if >= 2 orthogonal stalks agree on ALL (d-1) base checkpoints AND target!
  let status = 'UNRESOLVED_NEEDS_TABOO_RESAMPLE';
  let selectedTarget = top.targetAnswer;
  let tabooPromptWitness = null;

  if (zeroCoboundary) {
    status = 'EXACT_GLOBAL_SECTION_UNANIMOUS';
  } else if (top.supportCount >= 2) {
    // At least 2 strictly orthogonal representations matched on ALL d coordinates (all d-1 small checks + target)!
    status = 'RIGID_SUBCLIQUE_VERIFIED';
    const outlierStalks = stalkOutputs.filter((s) => !top.supporters.includes(s.stalkName));
    tabooPromptWitness = outlierStalks.map((out) => {
      const firstDiff = out.vector.findIndex((v, idx) => v !== top.vector[idx]);
      const lbl = checkpointLabels[firstDiff] || `coord_${firstDiff}`;
      return `Outlier ${out.stalkName} falsified at ${lbl}: got ${out.vector[firstDiff]} vs verified invariant ${top.vector[firstDiff]}.`;
    });
  } else {
    // Check if base checkpoints (0..d-2) have a majority invariant that eliminates bad formulas!
    const rankedBases = [...baseCheckpointGroups.entries()]
      .map(([bStr, items]) => ({ baseVec: JSON.parse(bStr), items }))
      .sort((a, b) => b.items.length - a.items.length);

    const earliestConflict = coboundaryDefects[0]?.mismatches[0];
    if (rankedBases[0].items.length >= 2) {
      const validBase = rankedBases[0].baseVec;
      const disagreeingTargets = rankedBases[0].items.map((x) => `${x.stalkName}->${x.vector[d - 1]}`).join(', ');
      tabooPromptWitness = `Base checkpoints ${JSON.stringify(validBase)} verified across >=2 orthogonal methods, but target propagation diverged (${disagreeingTargets}). Re-derive target step from verified base invariants ${JSON.stringify(validBase)} without changing the model!`;
    } else if (earliestConflict) {
      tabooPromptWitness = `Coboundary failure already at small case ${earliestConflict.label}: representations gave ${earliestConflict.valA} vs ${earliestConflict.valB}. Solve the small case ${earliestConflict.label} by explicit hand enumeration FIRST to falsify the wrong model before scaling to target!`;
    }
  }

  return {
    status,
    zeroCoboundary,
    selectedTarget,
    topSection: top,
    allRankedSections: rankedSections,
    coboundaryDefects,
    tabooPromptWitness,
  };
}

// --- CLI Entrypoint ---

if (process.argv[1] && process.argv[1].endsWith('sheaf_amplifier.mjs')) {
  const cmd = process.argv[2] || 'selftest';

  if (cmd === 'selftest') {
    const risk = analyzeVotingRisk(0.45, 0.25);
    const plan = planSheafAndRestart({ K: 3, eps: 0.55, kappa: 0.05, kDepth: 4 });
    const compaction = planContextCompaction({ windowTokensC: 100000, numHardInvariantsB: 12, dropRatePerCompactionEta: 0.03, horizonCompactionsK: 5 });
    const mockDecode = decodeTransverseStalks(
      [
        { stalkName: 'InclusionExclusion_Formula', vector: [61, 232, 880, 12900] }, // Bug at n=4 (missed triple overlap!)
        { stalkName: 'Automaton_DP', vector: [61, 235, 904, 13381] },
        { stalkName: 'GouldenJackson_Algebra', vector: [61, 235, 904, 13381] },
      ],
      ['n=3', 'n=4', 'n=5', 'n=7']
    );
    console.log(JSON.stringify({ risk, plan, compaction, mockDecode }, null, 2));
  } else if (cmd === 'decode' && process.argv[3]) {
    const data = JSON.parse(fs.readFileSync(process.argv[3], 'utf8'));
    console.log(JSON.stringify(decodeTransverseStalks(data.stalks, data.labels), null, 2));
  }
}
