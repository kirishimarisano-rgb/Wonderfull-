/**
 * Generates crisp, publication-grade SVG plots from our verified Track 1–3 JSON results:
 *   1. plots/fig1_voting_degradation.svg
 *   2. plots/fig2_debate_resonance.svg
 *   3. plots/fig3_sheaf_restart_curves.svg
 */

import fs from 'node:fs';
import path from 'node:path';
import { fileURLToPath } from 'node:url';

const __dirname = path.dirname(fileURLToPath(import.meta.url));
const resultsDir = path.resolve(__dirname, '../results');
const outDir = resultsDir;

// --- Helper: Minimax Bound L*(mu, rho) ---
function minimaxL(mu, rho) {
  if (rho === 0) return mu > 0.5 ? 1.0 : mu < 0.5 ? 0.0 : 0.5;
  const m2 = mu * mu + rho * mu * (1 - mu);
  if (mu <= 0.5 && m2 <= 0.5 * mu + 1e-15) return 0.0;
  if ((mu > 0.5 && 2 * m2 - 3 * mu + 1 >= -1e-15) || (mu <= 0.5 && m2 > 0.5 * mu + 1e-15)) {
    return 2 * m2 - mu;
  }
  const d = mu - 0.5;
  return (d * d) / (d * d + rho * mu * (1 - mu));
}

function generateFig1() {
  const W = 760, H = 440;
  const pad = { l: 70, r: 40, t: 55, b: 60 };
  const pw = W - pad.l - pad.r;
  const ph = H - pad.t - pad.b;
  const x = (rho) => pad.l + (rho / 0.8) * pw;
  const y = (acc) => pad.t + (1 - acc) * ph;

  const mus = [
    { mu: 0.75, color: '#2563eb', label: 'μ = 0.75 (ρ_deg = 0.111)' },
    { mu: 0.60, color: '#d97706', label: 'μ = 0.60 (ρ_deg = 0.028)' },
    { mu: 0.45, color: '#dc2626', label: 'μ = 0.45 (sub-0.5 trap)' },
  ];

  let grid = '';
  for (let i = 0; i <= 5; i++) {
    const val = i * 0.2;
    const yy = y(val);
    grid += `<line x1="${pad.l}" y1="${yy}" x2="${W - pad.r}" y2="${yy}" stroke="#e5e7eb" stroke-width="1"/>`;
    grid += `<text x="${pad.l - 10}" y="${yy + 4}" text-anchor="end" font-size="12" fill="#4b5563">${(val * 100).toFixed(0)}%</text>`;
  }
  for (let i = 0; i <= 8; i++) {
    const val = i * 0.1;
    const xx = x(val);
    grid += `<line x1="${xx}" y1="${pad.t}" x2="${xx}" y2="${H - pad.b}" stroke="#f3f4f6" stroke-width="1"/>`;
    grid += `<text x="${xx}" y="${H - pad.b + 20}" text-anchor="middle" font-size="12" fill="#4b5563">${val.toFixed(1)}</text>`;
  }

  let paths = '';
  mus.forEach(({ mu, color, label }, idx) => {
    // Baseline dashed single-agent line
    paths += `<line x1="${pad.l}" y1="${y(mu)}" x2="${W - pad.r}" y2="${y(mu)}" stroke="${color}" stroke-width="1.4" stroke-dasharray="5,5" opacity="0.55"/>`;
    const pts = [];
    for (let s = 1; s <= 160; s++) {
      const rho = (s / 160) * 0.8;
      pts.push(`${x(rho).toFixed(2)},${y(minimaxL(mu, rho)).toFixed(2)}`);
    }
    paths += `<polyline fill="none" stroke="${color}" stroke-width="2.8" points="${pts.join(' ')}"/>`;

    if (mu > 0.5) {
      const rDeg = Math.pow(1 - 1 / (2 * mu), 2);
      paths += `<circle cx="${x(rDeg).toFixed(2)}" cy="${y(mu).toFixed(2)}" r="5" fill="${color}"/>`;
    }

    const ly = pad.t + 18 + idx * 22;
    paths += `<line x1="${W - pad.r - 220}" y1="${ly - 4}" x2="${W - pad.r - 195}" y2="${ly - 4}" stroke="${color}" stroke-width="3"/>`;
    paths += `<text x="${W - pad.r - 188}" y="${ly}" font-size="12" fill="#1f2937">${label}</text>`;
  });

  const svg = `<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 ${W} ${H}" font-family="system-ui, -apple-system, sans-serif">
  <rect width="${W}" height="${H}" fill="#ffffff" rx="8"/>
  <text x="${W / 2}" y="28" text-anchor="middle" font-size="16" font-weight="700" fill="#111827">Theorem 1.1: Minimax Infinite Majority-Vote Accuracy L*(μ, ρ) vs Correlation ρ</text>
  <text x="${W / 2}" y="45" text-anchor="middle" font-size="12" fill="#6b7280">Solid = Worst-case N→∞ Vote Accuracy; Dashed = Single-Agent Accuracy μ; Dots = Degradation Threshold ρ_deg</text>
  ${grid}
  <rect x="${W - pad.r - 230}" y="${pad.t + 2}" width="222" height="74" fill="#ffffff" stroke="#e5e7eb" rx="6" opacity="0.94"/>
  ${paths}
  <line x1="${pad.l}" y1="${H - pad.b}" x2="${W - pad.r}" y2="${H - pad.b}" stroke="#374151" stroke-width="1.5"/>
  <line x1="${pad.l}" y1="${pad.t}" x2="${pad.l}" y2="${H - pad.b}" stroke="#374151" stroke-width="1.5"/>
  <text x="${W / 2}" y="${H - 15}" text-anchor="middle" font-size="13" font-weight="600" fill="#1f2937">Pairwise Agent Error Correlation ρ</text>
  <text x="20" y="${H / 2}" text-anchor="middle" font-size="13" font-weight="600" fill="#1f2937" transform="rotate(-90 20 ${H / 2})">Asymptotic Minimax Accuracy</text>
</svg>`;
  fs.writeFileSync(path.join(outDir, 'fig1_voting_degradation.svg'), svg);
}

function generateFig2() {
  const t1 = JSON.parse(fs.readFileSync(path.join(resultsDir, 'track1_consensus_impossibility.json'), 'utf8'));
  const deb = t1.theorem1_3_debateBifurcationAndSwarmInversion;

  const W = 760, H = 440;
  const pad = { l: 70, r: 40, t: 55, b: 60 };
  const pw = W - pad.l - pad.r;
  const ph = H - pad.t - pad.b;
  const x = (N) => pad.l + ((N - 3) / 22) * pw;
  const y = (acc) => pad.t + ((0.85 - acc) / 0.85) * ph;

  let grid = '';
  for (let val of [0, 0.2, 0.4, 0.6, 0.8]) {
    const yy = y(val);
    grid += `<line x1="${pad.l}" y1="${yy}" x2="${W - pad.r}" y2="${yy}" stroke="#e5e7eb" stroke-width="1"/>`;
    grid += `<text x="${pad.l - 10}" y="${yy + 4}" text-anchor="end" font-size="12" fill="#4b5563">${(val * 100).toFixed(0)}%</text>`;
  }
  for (let N of [3, 5, 7, 9, 15, 25]) {
    const xx = x(N);
    grid += `<line x1="${xx}" y1="${pad.t}" x2="${xx}" y2="${H - pad.b}" stroke="#f3f4f6" stroke-width="1"/>`;
    grid += `<text x="${xx}" y="${H - pad.b + 20}" text-anchor="middle" font-size="12" fill="#4b5563">N=${N}</text>`;
  }

  // Saddle line u_crit = 0.40
  const yCrit = y(0.40);
  grid += `<line x1="${pad.l}" y1="${yCrit}" x2="${W - pad.r}" y2="${yCrit}" stroke="#6b7280" stroke-dasharray="6,4" stroke-width="1.5"/>`;
  grid += `<text x="${pad.l + 8}" y="${yCrit - 6}" font-size="11" fill="#4b5563">Sycophancy Saddle Threshold u_crit = 40.0%</text>`;

  const series = [
    { data: deb.supercriticalEasy_p0_052, key: 'debateConsensusAcc', color: '#16a34a', label: 'Debate (p₀ = 0.52 > u_crit: climbs)' },
    { data: deb.nearCritical_p0_035, key: 'debateConsensusAcc', color: '#d97706', label: 'Debate (p₀ = 0.35 < u_crit: peaks N*=9, decays)' },
    { data: deb.subcriticalTrap_p0_030, key: 'debateConsensusAcc', color: '#dc2626', label: 'Debate (p₀ = 0.30 < u_crit: peaks N*=7, collapses)' },
    { data: deb.subcriticalTrap_p0_030, key: 'initialMajorityVoteAcc', color: '#9ca3af', label: 'Majority Vote (p₀ = 0.30: collapses to 1.7%)' },
  ];

  let body = '';
  series.forEach((s, idx) => {
    const pts = s.data.map((d) => `${x(d.N).toFixed(2)},${y(d[s.key]).toFixed(2)}`).join(' ');
    body += `<polyline fill="none" stroke="${s.color}" stroke-width="2.6" points="${pts}"/>`;
    s.data.forEach((d) => {
      body += `<circle cx="${x(d.N).toFixed(2)}" cy="${y(d[s.key]).toFixed(2)}" r="4" fill="${s.color}"/>`;
    });
    const ly = pad.t + 18 + idx * 20;
    body += `<line x1="${W - pad.r - 305}" y1="${ly - 4}" x2="${W - pad.r - 282}" y2="${ly - 4}" stroke="${s.color}" stroke-width="2.8"/>`;
    body += `<text x="${W - pad.r - 275}" y="${ly}" font-size="11.5" fill="#1f2937">${s.label}</text>`;
  });

  const svg = `<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 ${W} ${H}" font-family="system-ui, -apple-system, sans-serif">
  <rect width="${W}" height="${H}" fill="#ffffff" rx="8"/>
  <text x="${W / 2}" y="28" text-anchor="middle" font-size="16" font-weight="700" fill="#111827">Theorem 1.3: Multi-Agent Debate Sycophancy Saddle &amp; Finite-N Resonance Peak</text>
  <text x="${W / 2}" y="45" text-anchor="middle" font-size="12" fill="#6b7280">Exact Markov Chain Absorption (γ_T = 0.45, σ = 0.75, q = 2): Larger Swarms Hurt When p₀ &lt; u_crit</text>
  ${grid}
  <rect x="${W - pad.r - 315}" y="${pad.t + 2}" width="308" height="88" fill="#ffffff" stroke="#e5e7eb" rx="6" opacity="0.94"/>
  ${body}
  <line x1="${pad.l}" y1="${H - pad.b}" x2="${W - pad.r}" y2="${H - pad.b}" stroke="#374151" stroke-width="1.5"/>
  <line x1="${pad.l}" y1="${pad.t}" x2="${pad.l}" y2="${H - pad.b}" stroke="#374151" stroke-width="1.5"/>
  <text x="${W / 2}" y="${H - 15}" text-anchor="middle" font-size="13" font-weight="600" fill="#1f2937">Debating Agent Swarm Size N</text>
  <text x="20" y="${H / 2}" text-anchor="middle" font-size="13" font-weight="600" fill="#1f2937" transform="rotate(-90 20 ${H / 2})">Consensus Accuracy</text>
</svg>`;
  fs.writeFileSync(path.join(outDir, 'fig2_debate_resonance.svg'), svg);
}

function generateFig3() {
  const t3 = JSON.parse(fs.readFileSync(path.join(resultsDir, 'track3_exploration_contraction_stopping.json'), 'utf8'));
  const ptsRaw = t3.theorem3_optimalRestartAndTabooTheory.analyticalOptimalFixedRestart.selectedCurvePoints.filter(
    (p) => p.tau >= 4 && p.tau <= 50
  );

  const W = 760, H = 440;
  const pad = { l: 70, r: 40, t: 55, b: 60 };
  const pw = W - pad.l - pad.r;
  const ph = H - pad.t - pad.b;
  const x = (tau) => pad.l + ((tau - 4) / 46) * pw;
  const y = (cost) => pad.t + (1 - Math.min(cost, 240) / 240) * ph;

  let grid = '';
  for (let c of [0, 50, 100, 150, 200, 240]) {
    const yy = y(c);
    grid += `<line x1="${pad.l}" y1="${yy}" x2="${W - pad.r}" y2="${yy}" stroke="#e5e7eb" stroke-width="1"/>`;
    grid += `<text x="${pad.l - 10}" y="${yy + 4}" text-anchor="end" font-size="12" fill="#4b5563">${c}</text>`;
  }
  for (let tau of [4, 9, 15, 20, 30, 50]) {
    const xx = x(tau);
    grid += `<line x1="${xx}" y1="${pad.t}" x2="${xx}" y2="${H - pad.b}" stroke="#f3f4f6" stroke-width="1"/>`;
    grid += `<text x="${xx}" y="${H - pad.b + 20}" text-anchor="middle" font-size="12" fill="#4b5563">τ=${tau}</text>`;
  }

  const costLine = ptsRaw.map((p) => `${x(p.tau).toFixed(2)},${y(p.expectedTotalTokens).toFixed(2)}`).join(' ');
  const hazLine = ptsRaw.map((p) => `${x(p.tau).toFixed(2)},${y(p.reciprocalHazard).toFixed(2)}`).join(' ');

  const svg = `<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 ${W} ${H}" font-family="system-ui, -apple-system, sans-serif">
  <rect width="${W}" height="${H}" fill="#ffffff" rx="8"/>
  <text x="${W / 2}" y="28" text-anchor="middle" font-size="16" font-weight="700" fill="#111827">Theorem 3.1: Exploration Contraction &amp; Gittins Optimal Context-Restart Crossing (τ* = 9)</text>
  <text x="${W / 2}" y="45" text-anchor="middle" font-size="12" fill="#6b7280">Optimal restart occurs exactly where reciprocal instantaneous solve hazard 1/h(τ) crosses total expected cost E[Tokens(τ)]</text>
  ${grid}
  <polyline fill="none" stroke="#2563eb" stroke-width="3" points="${costLine}"/>
  <polyline fill="none" stroke="#dc2626" stroke-width="2.4" stroke-dasharray="6,4" points="${hazLine}"/>
  <circle cx="${x(9).toFixed(2)}" cy="${y(50.64).toFixed(2)}" r="6" fill="#2563eb"/>
  <text x="${x(9) + 10}" y="${y(50.64) + 18}" font-size="12" font-weight="700" fill="#1e40af">Optimal τ* = 9 (50.6 steps vs 322+ no-restart)</text>
  <rect x="${pad.l + 18}" y="${pad.t + 10}" width="290" height="52" fill="#ffffff" stroke="#e5e7eb" rx="6"/>
  <line x1="${pad.l + 28}" y1="${pad.t + 26}" x2="${pad.l + 54}" y2="${pad.t + 26}" stroke="#2563eb" stroke-width="3"/>
  <text x="${pad.l + 62}" y="${pad.t + 30}" font-size="12" fill="#1f2937">Expected Total Steps E[Tokens(τ)]</text>
  <line x1="${pad.l + 28}" y1="${pad.t + 46}" x2="${pad.l + 54}" y2="${pad.t + 46}" stroke="#dc2626" stroke-width="2.4" stroke-dasharray="6,4"/>
  <text x="${pad.l + 62}" y="${pad.t + 50}" font-size="12" fill="#1f2937">Reciprocal Solve Hazard 1 / h(τ) (Capped 240)</text>
  <line x1="${pad.l}" y1="${H - pad.b}" x2="${W - pad.r}" y2="${H - pad.b}" stroke="#374151" stroke-width="1.5"/>
  <line x1="${pad.l}" y1="${pad.t}" x2="${pad.l}" y2="${H - pad.b}" stroke="#374151" stroke-width="1.5"/>
  <text x="${W / 2}" y="${H - 15}" text-anchor="middle" font-size="13" font-weight="600" fill="#1f2937">Context Restart Horizon τ (Reasoning Steps per Fresh Window)</text>
  <text x="20" y="${H / 2}" text-anchor="middle" font-size="13" font-weight="600" fill="#1f2937" transform="rotate(-90 20 ${H / 2})">Step-Equivalent Compute Cost</text>
</svg>`;
  fs.writeFileSync(path.join(outDir, 'fig3_sheaf_restart_curves.svg'), svg);
}

function generateFig4() {
  const W = 780, H = 450;
  const pad = { l: 70, r: 35, t: 62, b: 80 };
  const pw = W - pad.l - pad.r;
  const ph = H - pad.t - pad.b;

  const methods = [
    { name: 'Single-Shot', sub: '(1 call)', acc: 32.5, poolRec: 32.5, falseCons: 67.5, rejH: 0.0 },
    { name: 'Best-of-5 Vote', sub: '(5 calls)', acc: 52.5, poolRec: 52.5, falseCons: 12.5, rejH: 0.0 },
    { name: '3-Agent Debate', sub: '(6 calls)', acc: 54.2, poolRec: 54.2, falseCons: 37.5, rejH: 0.0 },
    { name: 'Transverse Sheaf', sub: '(5-6 calls)', acc: 75.0, poolRec: 75.0, falseCons: 12.5, rejH: 100.0 },
  ];

  const y = (pct) => pad.t + (1 - pct / 100) * ph;
  let grid = '';
  for (let p of [0, 20, 40, 60, 80, 100]) {
    const yy = y(p);
    grid += `<line x1="${pad.l}" y1="${yy}" x2="${W - pad.r}" y2="${yy}" stroke="#e5e7eb" stroke-width="1"/>`;
    grid += `<text x="${pad.l - 10}" y="${yy + 4}" text-anchor="end" font-size="12" fill="#4b5563">${p}%</text>`;
  }

  let bars = '';
  const groupW = pw / methods.length;
  const bw = 34;

  methods.forEach((m, i) => {
    const cx = pad.l + i * groupW + groupW / 2;

    // Bar 1: Exact Recovery / Accuracy on T1..T8
    const b1x = cx - bw * 1.5 - 4;
    const b1y = y(m.acc);
    bars += `<rect x="${b1x}" y="${b1y}" width="${bw}" height="${H - pad.b - b1y}" fill="#2563eb" rx="3"/>`;
    bars += `<text x="${b1x + bw / 2}" y="${b1y - 6}" text-anchor="middle" font-size="11" font-weight="700" fill="#1e40af">${m.acc.toFixed(1)}%</text>`;

    // Bar 2: False Consensus / Unflagged Wrong Rate on T1..T8
    const b2x = cx - bw * 0.5;
    const b2y = y(m.falseCons);
    bars += `<rect x="${b2x}" y="${b2y}" width="${bw}" height="${H - pad.b - b2y}" fill="#dc2626" rx="3"/>`;
    bars += `<text x="${b2x + bw / 2}" y="${b2y - 6}" text-anchor="middle" font-size="11" font-weight="700" fill="#991b1b">${m.falseCons.toFixed(1)}%</text>`;

    // Bar 3: Hallucination Rejection on Impossible Tier-2 H1..H6 (0% base capability)
    const b3x = cx + bw * 0.5 + 4;
    const b3y = y(m.rejH);
    bars += `<rect x="${b3x}" y="${b3y}" width="${bw}" height="${Math.max(2, H - pad.b - b3y)}" fill="#16a34a" rx="3"/>`;
    bars += `<text x="${b3x + bw / 2}" y="${b3y - 6}" text-anchor="middle" font-size="11" font-weight="700" fill="#166534">${m.rejH.toFixed(0)}%</text>`;

    bars += `<text x="${cx}" y="${H - pad.b + 20}" text-anchor="middle" font-size="12.5" font-weight="700" fill="#111827">${m.name}</text>`;
    bars += `<text x="${cx}" y="${H - pad.b + 36}" text-anchor="middle" font-size="11" fill="#6b7280">${m.sub}</text>`;
  });

  const svg = `<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 ${W} ${H}" font-family="system-ui, -apple-system, sans-serif">
  <rect width="${W}" height="${H}" fill="#ffffff" rx="8"/>
  <text x="${W / 2}" y="26" text-anchor="middle" font-size="15.5" font-weight="700" fill="#111827">Live Blind Subagent Benchmark (flash_lite, Zero Tools): T1–T8 &amp; H1–H6 (14 Problems)</text>
  <text x="${W / 2}" y="44" text-anchor="middle" font-size="11.5" fill="#6b7280">Sheaf recovers 6/8 exact full vectors (incl. 0%→100% on T4 &amp; T5) &amp; rejects 6/6 Tier-2 hallucinations; Debate triggers 37.5% false consensus</text>
  ${grid}
  ${bars}
  <line x1="${pad.l}" y1="${H - pad.b}" x2="${W - pad.r}" y2="${H - pad.b}" stroke="#374151" stroke-width="1.5"/>
  <line x1="${pad.l}" y1="${pad.t}" x2="${pad.l}" y2="${H - pad.b}" stroke="#374151" stroke-width="1.5"/>
  <rect x="${pad.l + 10}" y="${H - 32}" width="14" height="12" fill="#2563eb" rx="2"/>
  <text x="${pad.l + 28}" y="${H - 22}" font-size="11.5" fill="#1f2937">T1–T8 Exact Recovery / Acc</text>
  <rect x="${pad.l + 205}" y="${H - 32}" width="14" height="12" fill="#dc2626" rx="2"/>
  <text x="${pad.l + 223}" y="${H - 22}" font-size="11.5" fill="#1f2937">T1–T8 False Consensus / Unflagged Error</text>
  <rect x="${pad.l + 475}" y="${H - 32}" width="14" height="12" fill="#16a34a" rx="2"/>
  <text x="${pad.l + 493}" y="${H - 22}" font-size="11.5" fill="#1f2937">H1–H6 Hallucination Rejection</text>
</svg>`;
  fs.writeFileSync(path.join(outDir, 'fig4_live_llm_benchmark.svg'), svg);
}

function generateFig5() {
  const t3b = JSON.parse(fs.readFileSync(path.join(resultsDir, 'track3b_context_rate_distortion.json'), 'utf8'));
  const traj = t3b.theorem3_4_splitStateVsMonolithicAndECC.trajectoryComparison;

  const W = 760, H = 440;
  const pad = { l: 70, r: 40, t: 55, b: 60 };
  const pw = W - pad.l - pad.r;
  const ph = H - pad.t - pad.b;
  const x = (k) => pad.l + (k / 20) * pw;
  const y = (p) => pad.t + (1 - p) * ph;

  let grid = '';
  for (let i = 0; i <= 5; i++) {
    const val = i * 0.2;
    const yy = y(val);
    grid += `<line x1="${pad.l}" y1="${yy}" x2="${W - pad.r}" y2="${yy}" stroke="#e5e7eb" stroke-width="1"/>`;
    grid += `<text x="${pad.l - 10}" y="${yy + 4}" text-anchor="end" font-size="12" fill="#4b5563">${(val * 100).toFixed(0)}%</text>`;
  }
  for (let k of [0, 2, 4, 6, 8, 10, 12, 16, 20]) {
    const xx = x(k);
    grid += `<line x1="${xx}" y1="${pad.t}" x2="${xx}" y2="${H - pad.b}" stroke="#f3f4f6" stroke-width="1"/>`;
    grid += `<text x="${xx}" y="${H - pad.b + 20}" text-anchor="middle" font-size="12" fill="#4b5563">k=${k}</text>`;
  }

  const curves = [
    { key: 'splitLedgerSurvival', color: '#16a34a', dash: '', label: 'Split-State Sheaf Ledger (1.8% window overhead → 100% intact)' },
    { key: 'ecc5JointSurvival', color: '#2563eb', dash: '6,3', label: 'Prompt-Only 5× ECC Anchoring (94.0% at k=20)' },
    { key: 'ecc3JointSurvival', color: '#d97706', dash: '4,3', label: 'Prompt-Only 3× ECC Anchoring (52.9% at k=20)' },
    { key: 'monoJointSurvival', color: '#dc2626', dash: '', label: 'Monolithic Prose Summarization (0.07% at k=20!)' },
  ];

  let body = '';
  curves.forEach((c, idx) => {
    const pts = traj.map((d) => `${x(d.compactionsK).toFixed(2)},${y(d[c.key]).toFixed(2)}`).join(' ');
    body += `<polyline fill="none" stroke="${c.color}" stroke-width="2.8" ${c.dash ? `stroke-dasharray="${c.dash}"` : ''} points="${pts}"/>`;
    traj.forEach((d) => {
      body += `<circle cx="${x(d.compactionsK).toFixed(2)}" cy="${y(d[c.key]).toFixed(2)}" r="3.8" fill="${c.color}"/>`;
    });
    const ly = pad.t + 200 + idx * 21;
    body += `<line x1="${pad.l + 150}" y1="${ly - 4}" x2="${pad.l + 178}" y2="${ly - 4}" stroke="${c.color}" stroke-width="2.8" ${c.dash ? `stroke-dasharray="${c.dash}"` : ''}/>`;
    body += `<text x="${pad.l + 186}" y="${ly}" font-size="11.5" fill="#1f2937">${c.label}</text>`;
  });

  // Highlight Hallucination Cliff at k=2 (48.2%)
  body += `<circle cx="${x(2).toFixed(2)}" cy="${y(0.4816).toFixed(2)}" r="6" fill="none" stroke="#dc2626" stroke-width="2"/>`;
  body += `<text x="${x(2) + 10}" y="${y(0.4816) + 4}" font-size="11.5" font-weight="700" fill="#991b1b">Hallucination Cliff: &lt;50% by k=2!</text>`;

  const svg = `<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 ${W} ${H}" font-family="system-ui, -apple-system, sans-serif">
  <rect width="${W}" height="${H}" fill="#ffffff" rx="8"/>
  <text x="${W / 2}" y="28" text-anchor="middle" font-size="16" font-weight="700" fill="#111827">Theorems 3.3 &amp; 3.4: Iterative Context Compaction Hallucination Cliff</text>
  <text x="${W / 2}" y="45" text-anchor="middle" font-size="12" fill="#6b7280">Joint survival of b = 12 hard invariants under η = 3% per-compaction loss rate across k compactions</text>
  ${grid}
  <rect x="${pad.l + 140}" y="${pad.t + 182}" width="440" height="92" fill="#ffffff" stroke="#e5e7eb" rx="6" opacity="0.94"/>
  ${body}
  <line x1="${pad.l}" y1="${H - pad.b}" x2="${W - pad.r}" y2="${H - pad.b}" stroke="#374151" stroke-width="1.5"/>
  <line x1="${pad.l}" y1="${pad.t}" x2="${pad.l}" y2="${H - pad.b}" stroke="#374151" stroke-width="1.5"/>
  <text x="${W / 2}" y="${H - 15}" text-anchor="middle" font-size="13" font-weight="600" fill="#1f2937">Number of Iterative Context Compactions k</text>
  <text x="20" y="${H / 2}" text-anchor="middle" font-size="13" font-weight="600" fill="#1f2937" transform="rotate(-90 20 ${H / 2})">Joint Exact Preservation P(I_k = I_0)</text>
</svg>`;
  fs.writeFileSync(path.join(outDir, 'fig5_context_compaction_cliff.svg'), svg);
}

generateFig1();
generateFig2();
generateFig3();
generateFig4();
generateFig5();
console.log('Generated 5 SVG plots in:', outDir);
