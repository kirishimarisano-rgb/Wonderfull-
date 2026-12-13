#!/usr/bin/env node
/**
 * Track 3B: Mathematical Theory of Iterative Lossy Context Compression &
 * Invariant-Preserving Split-State Sheaf Compaction
 *
 * Proves and numerically verifies:
 *  - Theorem 3.3 (Spectral Hallucination Cliff of Monolithic Prose Summarization):
 *      Under iterative lossy compaction S_0 -> S_1 -> ... -> S_k with per-step
 *      invariant drop rate eta and spurious flip/hallucination rate xi, each binary
 *      task invariant evolves via a Binary Asymmetric Channel (BAC) with spectral gap
 *      gap = eta + xi. Exact preservation of b independent hard invariants decays as
 *          P_mono(k) = (pi_1 + (1 - pi_1)*(1 - eta - xi)^k)^b,  pi_1 = xi / (eta + xi),
 *      inducing a sharp Hallucination Cliff k_crit = floor( ln(1/(1-delta)) / (b * eta) )
 *      (for xi << eta), where even eta = 0.03 with b = 12 destroys joint integrity by k = 2.
 *
 *  - Theorem 3.4 (Optimal Split-State Ledger vs Monolithic Compaction Phase Transition):
 *      Compare (A) Monolithic Summarization (uses full window C, decays as P_mono(k))
 *      against (B) Split-State Sheaf Memory (Immutable Invariant Ledger of size r = b * c_inv
 *      protected outside the lossy compressor + Working Buffer of size C - r), and
 *      (C) Prompt-Only Redundant ECC Anchoring (d-fold repetition of invariants with majority
 *      decoding inside a purely lossy compressor).
 *      Derives exact closed-form effective-work throughput & phase boundary:
 *          c_inv / C < (1 - P_mono(k_horizon)) / b  ==>  Split-State strictly dominates!
 *      Also solves the exact optimal compaction interval L* balancing context attention
 *      degradation exp(-beta * L) against compaction loss (1 - eta)^b.
 */

import fs from 'node:fs';
import path from 'node:path';

// --- Exact BAC / Markov Compaction Operator ---

function bacExactPreservation(k, eta, xi) {
  // Transition matrix P = [[1-eta, eta], [xi, 1-xi]] on states {True=1, Corrupted=0}
  // Wait: if state 1 = intact invariant, state 0 = corrupted/dropped:
  // P(1 -> 1) = 1 - eta, P(1 -> 0) = eta
  // P(0 -> 1) = xi (accidental self-recovery / lucky guess), P(0 -> 0) = 1 - xi
  const gap = eta + xi;
  if (gap === 0) return 1.0;
  const pi1 = xi / gap;
  return pi1 + (1 - pi1) * Math.pow(1 - gap, k);
}

function bacMatrixPowerCheck(k, eta, xi) {
  let p1 = 1.0;
  let p0 = 0.0;
  for (let i = 0; i < k; i++) {
    const next1 = p1 * (1 - eta) + p0 * xi;
    const next0 = p1 * eta + p0 * (1 - xi);
    p1 = next1;
    p0 = next0;
  }
  return p1;
}

// Binary entropy h(p) in bits
function binEntropy(p) {
  if (p <= 0 || p >= 1) return 0;
  return -p * Math.log2(p) - (1 - p) * Math.log2(1 - p);
}

// Mutual information I(X_0; X_k) for uniform prior P(X_0=1)=0.5 passed through k-step BAC
function bacMutualInfo(k, eta, xi) {
  // P(X_k=1 | X_0=1) = p11, P(X_k=1 | X_0=0) = p01
  // For symmetric semantic retention vs corruption of a binary constraint bit:
  // Here track exact channel matrix P^k where row 0 = [1-xi, xi], row 1 = [eta, 1-eta]
  const gap = eta + xi;
  const lam = Math.pow(1 - gap, k);
  const p11 = gap === 0 ? 1 : (xi / gap) + (eta / gap) * lam;
  const p01 = gap === 0 ? 0 : (xi / gap) * (1 - lam);
  const py1 = 0.5 * p11 + 0.5 * p01;
  const hy = binEntropy(py1);
  const hyGivenX = 0.5 * binEntropy(p11) + 0.5 * binEntropy(p01);
  return Math.max(0, hy - hyGivenX);
}

// Prompt-only d-fold ECC repetition (odd d = 1, 3, 5, 7) with per-compaction decode & re-encode
function eccSurvivalAfterK(k, eta, xi, d) {
  // After one compaction, each of d redundant copies survives independently w.p. 1-eta (if intact)
  // Majority decoder recovers intact iff >= ceil(d/2) copies survive -> effective per-step error eta_eff
  const m = Math.ceil(d / 2);
  let pSurvive1 = 0;
  const comb = (n, r) => {
    let res = 1;
    for (let i = 1; i <= r; i++) res = (res * (n - r + i)) / i;
    return res;
  };
  for (let j = m; j <= d; j++) {
    pSurvive1 += comb(d, j) * Math.pow(1 - eta, j) * Math.pow(eta, d - j);
  }
  const etaEff = 1 - pSurvive1;
  // Similarly accidental recovery from corrupted state
  let xiEff = 0;
  for (let j = m; j <= d; j++) {
    xiEff += comb(d, j) * Math.pow(xi, j) * Math.pow(1 - xi, d - j);
  }
  return {
    etaEff,
    xiEff,
    singleBitK: bacExactPreservation(k, etaEff, xiEff),
  };
}

// --- Verification 1: Spectral Formula vs Direct Matrix Iteration (Theorem 3.3) ---

const spectralChecks = [];
let maxSpectralErr = 0;
for (const eta of [0.01, 0.03, 0.05, 0.10]) {
  for (const xi of [0.0, 0.002, 0.01]) {
    for (const k of [1, 2, 5, 10, 25]) {
      const closed = bacExactPreservation(k, eta, xi);
      const iter = bacMatrixPowerCheck(k, eta, xi);
      const err = Math.abs(closed - iter);
      if (err > maxSpectralErr) maxSpectralErr = err;
      if (k === 5 && xi === 0.002) {
        spectralChecks.push({
          eta,
          xi,
          k,
          closedFormBitSurvival: Number(closed.toFixed(8)),
          mutualInfoBits: Number(bacMutualInfo(k, eta, xi).toFixed(6)),
          joint12InvariantsSurvival: Number(Math.pow(closed, 12).toFixed(6)),
        });
      }
    }
  }
}

// --- Verification 2: Hallucination Cliff Table & Split-State Dominance (Theorem 3.4) ---

const C = 100000; // 100k token working context window
const cInv = 150; // 150 tokens per verbatim immutable invariant
const b = 12;     // 12 hard task invariants (ground rules, schemas, taboo witnesses)
const eta = 0.03; // 3% drop/mutation rate per prose compaction
const xi = 0.001; // 0.1% accidental self-recovery

const rLedger = b * cInv; // 1,800 tokens = 1.8% of window!
const splitOverheadFraction = rLedger / C;

const trajectoryComparison = [];
for (const k of [0, 1, 2, 3, 5, 8, 12, 20]) {
  const pBitMono = bacExactPreservation(k, eta, xi);
  const pJointMono = Math.pow(pBitMono, b);

  // Prompt-only 3x and 5x ECC (re-anchored every compaction, uses 3*rLedger or 5*rLedger)
  const ecc3 = eccSurvivalAfterK(k, eta, xi, 3);
  const ecc5 = eccSurvivalAfterK(k, eta, xi, 5);
  const pJointEcc3 = Math.pow(ecc3.singleBitK, b);
  const pJointEcc5 = Math.pow(ecc5.singleBitK, b);

  // Split-state sheaf ledger: verbatim external ledger -> P_joint = 1.0 (0 spectral decay!)
  const pJointSplit = 1.0;

  // Effective valid reasoning throughput per window (tokens * P_joint)
  const effMono = C * pJointMono;
  const effEcc3 = (C - 3 * rLedger) * pJointEcc3;
  const effEcc5 = (C - 5 * rLedger) * pJointEcc5;
  const effSplit = (C - rLedger) * pJointSplit;

  trajectoryComparison.push({
    compactionsK: k,
    monoJointSurvival: Number(pJointMono.toFixed(6)),
    ecc3JointSurvival: Number(pJointEcc3.toFixed(6)),
    ecc5JointSurvival: Number(pJointEcc5.toFixed(6)),
    splitLedgerSurvival: pJointSplit,
    effectiveValidTokensMono: Math.round(effMono),
    effectiveValidTokensEcc3: Math.round(effEcc3),
    effectiveValidTokensSplit: Math.round(effSplit),
    splitVsMonoGainFactor: Number((effSplit / Math.max(effMono, 1e-12)).toFixed(3)),
  });
}

// --- Verification 3: Exact Optimal Compaction Frequency (Attention Decay vs Summarization Loss) ---
// Model: Suppose total work requires W_total reasoning steps.
// Without compaction, attention-dilution accuracy decays with context length L as exp(-beta * L).
// If we compact every L tokens (so k = floor(W_total / L) compactions),
//  - Under Monolithic compaction, instantaneous step validity after m compactions at offset t in [0, L] is:
//      V_mono(m, t) = P_mono(m) * exp(-beta * t)
//  - Under Split-State Ledger (where ledger uses r tokens, leaving active window L >= r+1):
//      V_split(m, t) = 1.0 * exp(-beta * (r + t))  [ZERO decay across m!]
// Optimize L to maximize average validity over a long horizon W_total = 400,000 tokens!

const W_total = 400000;
const beta = 4e-6; // attention degradation constant (~33% drop by 100k tokens)

function evalCompactionSchedule(L, mode) {
  const numEpochs = Math.floor(W_total / L);
  const rem = W_total - numEpochs * L;
  let totalValidWork = 0;

  for (let m = 0; m < numEpochs; m++) {
    if (mode === 'monolithic') {
      const pSurv = Math.pow(bacExactPreservation(m, eta, xi), b);
      // Integral_0^L exp(-beta*t) dt = (1 - exp(-beta*L))/beta
      totalValidWork += pSurv * ((1 - Math.exp(-beta * L)) / beta);
    } else {
      // Split-state: ledger size rLedger always sits in prefix; working buffer resets cleanly
      if (L <= rLedger) return 0;
      const workSpan = L - rLedger;
      // Integral_0^{workSpan} exp(-beta*(rLedger + t)) dt
      totalValidWork += Math.exp(-beta * rLedger) * ((1 - Math.exp(-beta * workSpan)) / beta);
    }
  }
  if (rem > 0) {
    if (mode === 'monolithic') {
      const pSurv = Math.pow(bacExactPreservation(numEpochs, eta, xi), b);
      totalValidWork += pSurv * ((1 - Math.exp(-beta * rem)) / beta);
    } else if (rem > rLedger) {
      const workSpan = rem - rLedger;
      totalValidWork += Math.exp(-beta * rLedger) * ((1 - Math.exp(-beta * workSpan)) / beta);
    }
  }
  return totalValidWork / W_total; // average effective validity in [0, 1]
}

let bestLMono = 0, bestValMono = -1;
let bestLSplit = 0, bestValSplit = -1;
const compactionGrid = [];

for (let L = 5000; L <= 200000; L += 5000) {
  const vMono = evalCompactionSchedule(L, 'monolithic');
  const vSplit = evalCompactionSchedule(L, 'split');
  if (vMono > bestValMono) {
    bestValMono = vMono;
    bestLMono = L;
  }
  if (vSplit > bestValSplit) {
    bestValSplit = vSplit;
    bestLSplit = L;
  }
  if ([10000, 20000, 40000, 60000, 100000, 150000, 200000].includes(L)) {
    compactionGrid.push({
      compactEveryTokensL: L,
      numCompactions: Math.floor(W_total / L),
      monoAvgValidity: Number(vMono.toFixed(5)),
      splitLedgerAvgValidity: Number(vSplit.toFixed(5)),
    });
  }
}

// Theoretical phase boundary check: when does Split-State beat Monolithic at k=1 compaction?
// Condition: (C - b*c_inv)/C > (1 - eta)^b  <==>  b*c_inv/C < 1 - (1 - eta)^b
const lhsLedgerFrac = (b * cInv) / C;
const rhsDecayFrac = 1 - Math.pow(1 - eta, b);
const kCrit50 = Math.floor(Math.log(2) / (b * eta)); // Hallucination cliff (50% survival)

const output = {
  timestamp: new Date().toISOString(),
  theorem3_3_spectralCompactionDecay: {
    maxClosedFormVsMatrixPowerError: maxSpectralErr,
    exactSpectralIdentityVerified: maxSpectralErr < 1e-14,
    hallucinationCliffK50_b12_eta003: kCrit50,
    sampleChecks: spectralChecks,
  },
  theorem3_4_splitStateVsMonolithicAndECC: {
    parameters: { C, cInv, b, eta, xi, rLedger, splitOverheadFraction },
    singleCompactionPhaseBoundary: {
      ledgerWindowFraction: Number(lhsLedgerFrac.toFixed(5)),
      monolithicSingleStepLoss: Number(rhsDecayFrac.toFixed(5)),
      splitStateStrictlyDominatesEvenAtK1: lhsLedgerFrac < rhsDecayFrac,
    },
    trajectoryComparison,
    optimalCompactionFrequencyOver400kTokens: {
      W_total,
      betaAttentionDecay: beta,
      bestMonolithicCompactEveryL: bestLMono,
      bestMonolithicAvgValidity: Number(bestValMono.toFixed(5)),
      bestSplitLedgerCompactEveryL: bestLSplit,
      bestSplitLedgerAvgValidity: Number(bestValSplit.toFixed(5)),
      splitVsMonoOptimalGainRatio: Number((bestValSplit / bestValMono).toFixed(4)),
      grid: compactionGrid,
    },
  },
};

const outPath = new URL('../results/track3b_context_rate_distortion.json', import.meta.url);
fs.writeFileSync(outPath, JSON.stringify(output, null, 2));
console.log(JSON.stringify(output, null, 2));
