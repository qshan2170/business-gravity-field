import { Muxer, ArrayBufferTarget } from "/vendor/mp4-muxer/build/mp4-muxer.mjs";

const W = 1920;
const H = 1080;
const FONT_SANS = '-apple-system, BlinkMacSystemFont, "Segoe UI", Roboto, Helvetica, Arial, sans-serif';
const FONT_SERIF = '"STIXGeneral", Georgia, "Times New Roman", serif';
const FONT_MONO = 'ui-monospace, "SF Mono", Menlo, Consolas, monospace';

const PAL = {
  bg: "#FAF8F4",
  bgDeep: "#F3EFE6",
  paper: "#FFFFFF",
  soft: "#F1F5F9",
  ink: "#131720",
  muted: "#4B5563",
  subtle: "#6B7280",
  border: "#D8DEE9",
  grid: "rgba(29, 78, 137, 0.055)",
  cobalt: "#1D4E89",
  cobaltSoft: "rgba(29, 78, 137, 0.10)",
  vermilion: "#B4432C",
  vermilionSoft: "rgba(180, 67, 44, 0.10)",
  sage: "#2E6F5E",
  sageSoft: "rgba(46, 111, 94, 0.10)",
  amber: "#92400E",
  amberSoft: "rgba(146, 64, 14, 0.10)",
  goldFill: "#D97706",
};

const TEX_KEYS = [
  "f_hjb", "f_lerner", "f_skiba", "f_G_def", "f_G_ge1", "f_Q_ceil",
  "f_coase", "f_resolvent", "f_kamke", "f_deter", "f_b_def",
  "sym_kappa", "sym_gM", "sym_delta", "sym_eta", "sym_F0",
  "f_case_bd", "f_case_coding", "f_case_nvda", "f_case_android", "f_case_video",
  "f_thm3_dichot", "f_eff_net", "f_eff_scale", "f_eff_matthew", "f_rat",
];

const canvas = document.getElementById("stage");
const ctx = canvas.getContext("2d", { alpha: false });
const texImgs = {};
let timeline = null;

// ---------------- Math & Easing Helpers ----------------
const clamp = (v, lo = 0, hi = 1) => Math.max(lo, Math.min(hi, v));
const lerp = (a, b, t) => a + (b - a) * clamp(t);
const easeOutCubic = (t) => 1 - Math.pow(1 - clamp(t), 3);
const easeOutBack = (t) => {
  const c1 = 1.70158;
  const c3 = c1 + 1;
  const u = clamp(t) - 1;
  return 1 + c3 * u * u * u + c1 * u * u;
};

function beatReveal(bIdx, curBeatIdx, bProg, delay = 0.0) {
  if (curBeatIdx > bIdx) return 1;
  if (curBeatIdx < bIdx) return 0;
  return easeOutCubic((bProg - delay) / 0.35);
}

// ---------------- Drawing Primitives ----------------
function drawRoundRect(x, y, w, h, r = 12, fill = null, stroke = null, lw = 1.5) {
  ctx.beginPath();
  ctx.roundRect(x, y, w, h, r);
  if (fill) {
    ctx.fillStyle = fill;
    ctx.fill();
  }
  if (stroke) {
    ctx.lineWidth = lw;
    ctx.strokeStyle = stroke;
    ctx.stroke();
  }
}

function drawText(text, x, y, {
  font = `600 24px ${FONT_SANS}`,
  color = PAL.ink,
  align = "left",
  baseline = "alphabetic",
  alpha = 1,
} = {}) {
  if (alpha <= 0.01) return;
  ctx.save();
  ctx.globalAlpha *= clamp(alpha);
  ctx.font = font;
  ctx.fillStyle = color;
  ctx.textAlign = align;
  ctx.textBaseline = baseline;
  ctx.fillText(text, x, y);
  ctx.restore();
}

function wrapLines(text, maxW, font) {
  ctx.save();
  ctx.font = font;
  const words = text.split(/\s+/);
  const lines = [];
  let cur = "";
  for (const w of words) {
    const test = cur ? `${cur} ${w}` : w;
    if (ctx.measureText(test).width <= maxW) {
      cur = test;
    } else {
      if (cur) lines.push(cur);
      cur = w;
    }
  }
  if (cur) lines.push(cur);
  ctx.restore();
  return lines;
}

function drawWrappedText(text, x, y, maxW, lineH, opts = {}) {
  const lines = wrapLines(text, maxW, opts.font || `400 22px ${FONT_SANS}`);
  lines.forEach((ln, idx) => drawText(ln, x, y + idx * lineH, opts));
  return lines.length;
}

function drawTex(key, cx, cy, maxW, maxH, alpha = 1) {
  const img = texImgs[key];
  if (!img || alpha <= 0.01) return { w: 0, h: 0 };
  const scale = Math.min(maxW / img.width, maxH / img.height);
  const w = img.width * scale;
  const h = img.height * scale;
  ctx.save();
  ctx.globalAlpha *= clamp(alpha);
  ctx.drawImage(img, cx - w / 2, cy - h / 2, w, h);
  ctx.restore();
  return { w, h };
}

function drawArrow(x1, y1, x2, y2, color, lw = 3, head = 12, alpha = 1) {
  if (alpha <= 0.01) return;
  const ang = Math.atan2(y2 - y1, x2 - x1);
  ctx.save();
  ctx.globalAlpha *= clamp(alpha);
  ctx.strokeStyle = color;
  ctx.fillStyle = color;
  ctx.lineWidth = lw;
  ctx.beginPath();
  ctx.moveTo(x1, y1);
  ctx.lineTo(x2, y2);
  ctx.stroke();
  ctx.beginPath();
  ctx.moveTo(x2, y2);
  ctx.lineTo(x2 - head * Math.cos(ang - 0.42), y2 - head * Math.sin(ang - 0.42));
  ctx.lineTo(x2 - head * Math.cos(ang + 0.42), y2 - head * Math.sin(ang + 0.42));
  ctx.closePath();
  ctx.fill();
  ctx.restore();
}

function drawCard(x, y, w, h, {
  title = "",
  badge = "",
  accent = PAL.cobalt,
  alpha = 1,
  fill = PAL.paper,
} = {}) {
  if (alpha <= 0.01) return;
  ctx.save();
  ctx.globalAlpha *= clamp(alpha);
  ctx.shadowColor = "rgba(19, 23, 32, 0.06)";
  ctx.shadowBlur = 18;
  ctx.shadowOffsetY = 6;
  drawRoundRect(x, y, w, h, 14, fill, PAL.border, 1.5);
  ctx.shadowColor = "transparent";
  drawRoundRect(x, y, 6, h, [14, 0, 0, 14], accent, null);
  if (title) {
    drawText(title, x + 28, y + 38, {
      font: `700 24px ${FONT_SANS}`,
      color: PAL.ink,
    });
  }
  if (badge) {
    ctx.font = `700 14px ${FONT_MONO}`;
    const bw = ctx.measureText(badge).width + 24;
    drawRoundRect(x + w - bw - 22, y + 18, bw, 28, 6, PAL.soft, PAL.border, 1);
    drawText(badge, x + w - bw / 2 - 22, y + 37, {
      font: `700 13px ${FONT_MONO}`,
      color: accent,
      align: "center",
    });
  }
  ctx.restore();
}

// ---------------- Background & Chrome ----------------
function drawBackground(t) {
  ctx.fillStyle = PAL.bg;
  ctx.fillRect(0, 0, W, H);

  // Subtle mathematical drafting grid
  ctx.save();
  ctx.strokeStyle = PAL.grid;
  ctx.lineWidth = 1;
  const step = 48;
  for (let gx = 0; gx <= W; gx += step) {
    ctx.beginPath();
    ctx.moveTo(gx, 0);
    ctx.lineTo(gx, H);
    ctx.stroke();
  }
  for (let gy = 0; gy <= H; gy += step) {
    ctx.beginPath();
    ctx.moveTo(0, gy);
    ctx.lineTo(W, gy);
    ctx.stroke();
  }
  // Gentle radial watermark glow on right stage
  const g = ctx.createRadialGradient(1420, 480, 40, 1420, 480, 620);
  g.addColorStop(0, "rgba(29, 78, 137, 0.045)");
  g.addColorStop(1, "rgba(250, 248, 244, 0)");
  ctx.fillStyle = g;
  ctx.fillRect(0, 0, W, H);
  ctx.restore();
}

function drawTopChrome(state, t, totalScenes, chromeAlpha = 1) {
  ctx.save();
  ctx.globalAlpha *= clamp(chromeAlpha);
  drawRoundRect(56, 20, W - 112, 54, 12, PAL.paper, PAL.border, 1.2);
  drawText("BUSINESS GRAVITY FIELD THEORY", 82, 54, {
    font: `700 17px ${FONT_MONO}`,
    color: PAL.cobalt,
  });

  // Scene pill badge center-left
  const sLabel = `${String(state.sIdx + 1).padStart(2, "0")}/${String(totalScenes).padStart(2, "0")} · ${state.scene.title.toUpperCase()}`;
  drawText(sLabel, 485, 53, {
    font: `600 16px ${FONT_SANS}`,
    color: PAL.muted,
  });

  // Lean badge + timestamp right
  drawRoundRect(W - 432, 31, 188, 32, 8, PAL.cobaltSoft, "rgba(29, 78, 137, 0.25)", 1);
  drawText("LEAN 4.36 VERIFIED", W - 338, 52, {
    font: `700 13px ${FONT_MONO}`,
    color: PAL.cobalt,
    align: "center",
  });

  const curStr = `${Math.floor(t / 60)}:${String(Math.floor(t % 60)).padStart(2, "0")}`;
  const totStr = `${Math.floor(timeline.total_duration / 60)}:${String(Math.floor(timeline.total_duration % 60)).padStart(2, "0")}`;
  drawText(`${curStr} / ${totStr}`, W - 82, 53, {
    font: `600 16px ${FONT_MONO}`,
    color: PAL.ink,
    align: "right",
  });
  ctx.restore();
}

function drawCaptions(text, alpha = 1) {
  if (!text || alpha <= 0.01) return;
  ctx.save();
  ctx.globalAlpha *= clamp(alpha);
  const bx = 140;
  const by = 928;
  const bw = W - 280;
  const bh = 112;
  ctx.shadowColor = "rgba(19, 23, 32, 0.14)";
  ctx.shadowBlur = 22;
  ctx.shadowOffsetY = 6;
  drawRoundRect(bx, by, bw, bh, 16, "#131720", "#2A3447", 1.5);
  ctx.shadowColor = "transparent";

  const font = `500 29px ${FONT_SANS}`;
  const lines = wrapLines(text, bw - 96, font);
  const lineH = 38;
  const startY = by + (bh - (lines.length - 1) * lineH) / 2 + 9;
  lines.slice(0, 2).forEach((ln, idx) => {
    drawText(ln, W / 2, startY + idx * lineH, {
      font,
      color: "#F8FAFC",
      align: "center",
    });
  });
  ctx.restore();
}

function drawFooterBar(t, duration, alpha = 1) {
  ctx.save();
  ctx.globalAlpha *= clamp(alpha);
  drawRoundRect(0, H - 8, W, 8, 0, PAL.border);
  const prog = clamp(t / Math.max(0.01, duration));
  drawRoundRect(0, H - 8, W * prog, 8, 0, PAL.cobalt);
  ctx.restore();
}

// ---------------- Timeline State Resolver ----------------
function getStateAt(t) {
  const scenes = timeline.scenes;
  let sIdx = scenes.length - 1;
  for (let i = 0; i < scenes.length; i++) {
    const s0 = scenes[i].start ?? scenes[i].start_time ?? 0;
    const s1 = scenes[i].end ?? scenes[i].end_time ?? 0;
    if (t >= s0 && t < s1) {
      sIdx = i;
      break;
    }
  }
  const scene = scenes[sIdx];
  const sceneStart = scene.start ?? scene.start_time ?? 0;
  const sceneEnd = scene.end ?? scene.end_time ?? 0;
  const sElapsed = Math.max(0, t - sceneStart);
  const sProg = clamp(sElapsed / Math.max(0.01, scene.duration));

  const beats = (scene.beat_timings || []).map((bt) => ({
    start: bt.start,
    end: bt.end,
    speechEnd: bt.speech_end ?? bt.end,
    text: bt.text,
    clauses: bt.clauses || [{ text: bt.text, start: bt.start, end: bt.end }],
  }));

  let bIdx = Math.max(0, beats.length - 1);
  for (let i = 0; i < beats.length; i++) {
    if (t >= beats[i].start && t < beats[i].end) {
      bIdx = i;
      break;
    }
  }
  const b = beats[bIdx] || { start: sceneStart, end: sceneEnd, speechEnd: sceneEnd, text: "", clauses: [] };
  const bProg = clamp((t - b.start) / Math.max(0.01, b.end - b.start));

  let activeClause = b.clauses[0] || { text: b.text };
  for (const cl of b.clauses) {
    if (t >= cl.start - 0.04 && t <= cl.end + 0.08) {
      activeClause = cl;
      break;
    }
  }

  return {
    sIdx,
    scene,
    sElapsed,
    sProg,
    bIdx,
    bProg,
    beatCount: beats.length,
    speechEnd: b.speechEnd,
    activeClauseText: activeClause ? activeClause.text : b.text,
  };
}

// ============================================================
// SCENE RENDERERS (Part I + Part II Only — 100% English)
// ============================================================

// Scene 1: The Compounding Paradox
function renderScene01(t, st) {
  const b0 = beatReveal(0, st.bIdx, st.bProg);
  const b1 = beatReveal(1, st.bIdx, st.bProg);
  const b2 = beatReveal(2, st.bIdx, st.bProg);

  // Header Question Banner
  drawCard(64, 96, 1792, 168, {
    title: "The Empirical Puzzle Across Software & Industrial Markets",
    badge: "SECTION 1 · MOTIVATION",
    accent: PAL.cobalt,
    alpha: b0,
  });
  drawText("Why do deep technical fortresses plateau linearly while ecosystems compound supercritically?", 92, 190, {
    font: `600 32px ${FONT_SERIF}`,
    color: PAL.cobalt,
    alpha: b0,
  });
  drawText("High standalone engineering quality (F0) + high gross margin (>85%) can still hit a finite ceiling Q* = F0 / mu_eff.", 92, 234, {
    font: `400 22px ${FONT_SANS}`,
    color: PAL.muted,
    alpha: b0,
  });

  // Left: Trajectory Chart Comparison
  drawCard(64, 290, 880, 610, {
    title: "Finite Technical Fortress vs. Supercritical Compounding",
    badge: "METZLER PHASE SPLIT",
    accent: PAL.vermilion,
    alpha: b0,
  });
  const ox = 148, oy = 815, pw = 740, ph = 390;
  drawArrow(ox, oy, ox + pw, oy, PAL.muted, 2.5, 10, b0);
  drawArrow(ox, oy, ox, oy - ph, PAL.muted, 2.5, 10, b0);
  drawText("Time t / Adoption Cohorts", ox + pw - 20, oy + 36, { font: `600 18px ${FONT_SANS}`, color: PAL.muted, align: "right", alpha: b0 });
  drawText("Active Flow Q(t)", ox + 14, oy - ph + 16, { font: `600 18px ${FONT_SANS}`, color: PAL.muted, alpha: b0 });

  // Exponential supercritical curve (G > 1)
  ctx.save();
  ctx.globalAlpha = clamp(b0);
  const traceP = easeOutCubic(clamp((st.sElapsed) / 2.2));
  ctx.beginPath();
  for (let i = 0; i <= 60; i++) {
    const u = (i / 60) * traceP;
    const px = ox + u * (pw - 40);
    const py = oy - 35 - 310 * Math.pow(u, 2.2);
    if (i === 0) ctx.moveTo(px, py);
    else ctx.lineTo(px, py);
  }
  ctx.strokeStyle = PAL.sage;
  ctx.lineWidth = 5;
  ctx.stroke();

  // Bounded linear fortress ceiling (G < 1)
  ctx.beginPath();
  for (let i = 0; i <= 60; i++) {
    const u = (i / 60) * traceP;
    const px = ox + u * (pw - 40);
    const py = oy - 35 - 155 * (1 - Math.exp(-4.2 * u));
    if (i === 0) ctx.moveTo(px, py);
    else ctx.lineTo(px, py);
  }
  ctx.strokeStyle = PAL.vermilion;
  ctx.lineWidth = 4.5;
  ctx.stroke();
  // Asymptote dashed line
  ctx.setLineDash([8, 6]);
  ctx.beginPath();
  ctx.moveTo(ox, oy - 190);
  ctx.lineTo(ox + pw - 35, oy - 190);
  ctx.strokeStyle = "rgba(180, 67, 44, 0.55)";
  ctx.lineWidth = 2;
  ctx.stroke();
  ctx.setLineDash([]);
  ctx.restore();

  drawText("G > 1 · Self-Reinforcing Flywheel", ox + pw - 24, oy - 344, { font: `700 19px ${FONT_SANS}`, color: PAL.sage, align: "right", alpha: b0 });
  drawText("G < 1 · Ceiling Q* = F0 / mu_eff", ox + pw - 24, oy - 208, { font: `700 19px ${FONT_SANS}`, color: PAL.vermilion, align: "right", alpha: b0 });

  // Right Top: HJB + Skiba Theorem Claim (Beat 1)
  drawCard(972, 290, 884, 290, {
    title: "Theorem 1 & Theorem 3 Synthesis",
    badge: "HJB · SKIBA · SPILLOVERS",
    accent: PAL.sage,
    alpha: b1,
  });
  drawTex("f_Q_ceil", 1175, 425, 280, 105, b1);
  drawWrappedText(
    "Below critical mass M_S(eta, theta), shocks collapse incumbents; splitting budget dilutes growth unless spillover s beats max(g1, g2).",
    1350, 385, 470, 34, { font: `500 21px ${FONT_SANS}`, color: PAL.ink, alpha: b1 }
  );

  // Right Bottom: Two Pillars Preview (Beat 2)
  drawCard(972, 608, 884, 292, {
    title: "Two Core Quantitative Pillars",
    badge: "V5 FRAMEWORK",
    accent: PAL.cobalt,
    alpha: b2,
  });
  drawRoundRect(1002, 684, 412, 184, 10, PAL.cobaltSoft, "rgba(29,78,137,0.25)", 1.2);
  drawText("1. Hill Secant & Skiba Mass", 1022, 722, { font: `700 20px ${FONT_SANS}`, color: PAL.cobalt, alpha: b2 });
  drawTex("f_G_def", 1208, 798, 280, 95, b2);

  drawRoundRect(1434, 684, 394, 184, 10, PAL.amberSoft, "rgba(146,64,14,0.25)", 1.2);
  drawText("2. Two-Layer Spillovers", 1454, 722, { font: `700 20px ${FONT_SANS}`, color: PAL.amber, alpha: b2 });
  drawTex("f_thm3_dichot", 1631, 798, 360, 80, b2);
}

// Scene 2: Lemma 1 & Theorem 1 - Dynamic HJB, Penetration Pricing & Skiba Threshold
function renderScene02(t, st) {
  const b0 = beatReveal(0, st.bIdx, st.bProg);
  const b1 = beatReveal(1, st.bIdx, st.bProg);
  const b2 = beatReveal(2, st.bIdx, st.bProg);
  const b3 = beatReveal(3, st.bIdx, st.bProg);
  const b4 = beatReveal(4, st.bIdx, st.bProg);

  // Left Top: Nonlocal HJB + Lerner-Jevons (Beats 0 & 1)
  drawCard(64, 96, 860, 420, {
    title: "Nonlocal HJB Control & Dynamic Penetration Pricing",
    badge: "LEMMA 1 & THM. 1",
    accent: PAL.cobalt,
    alpha: b0,
  });
  drawTex("f_hjb", 494, 198, 790, 84, b0);
  drawText("M(t): Installed base with Poisson shocks (eta, theta); Q = Q_pot(M) * exp(-alpha p)", 96, 282, {
    font: `500 18.5px ${FONT_SANS}`, color: PAL.muted, alpha: b0,
  });

  drawRoundRect(92, 336, 804, 152, 12, PAL.cobaltSoft, PAL.cobalt, 2 * clamp(b1));
  drawTex("f_lerner", 494, 394, 720, 68, b1);
  drawText("Lemma 1 (Lean verified): Optimal penetration p*(M) < c whenever kappa * psi > 1/alpha", 494, 464, {
    font: `600 17.5px ${FONT_SANS}`, color: PAL.cobalt, align: "center", alpha: b1,
  });

  // Left Bottom: 4 Core Parameters (Beats 2 & 3)
  drawCard(64, 540, 860, 360, {
    title: "Hill S-Shape, Hazard eta & Retention theta",
    badge: "PARAMETER DECODER",
    accent: PAL.sage,
    alpha: Math.max(b0, b2),
  });
  const syms = [
    { img: "sym_kappa", name: "Deposition Rate", desc: "Installed-base stickiness per customer flow Q", col: PAL.cobalt, rev: b0, x: 92, y: 616 },
    { img: "sym_gM", name: "Hill Saturation", desc: "S-shaped response peaking at secant M = K_M", col: PAL.sage, rev: b0, x: 500, y: 616 },
    { img: "sym_delta", name: "Decay Rate delta", desc: "Baseline moat depreciation rate", col: PAL.vermilion, rev: b2, x: 92, y: 752 },
    { img: "sym_eta", name: "Hazard & Retention", desc: "Shock arrival eta and surviving fraction theta", col: PAL.amber, rev: b3, x: 500, y: 752 },
  ];
  for (const s of syms) {
    ctx.save();
    ctx.globalAlpha *= clamp(s.rev);
    drawRoundRect(s.x, s.y, 386, 118, 10, PAL.soft, PAL.border, 1.2);
    drawTex(s.img, s.x + 50, s.y + 58, 76, 62, 1);
    drawText(s.name, s.x + 104, s.y + 44, { font: `700 20px ${FONT_SANS}`, color: s.col });
    drawWrappedText(s.desc, s.x + 104, s.y + 74, 268, 22, { font: `400 16px ${FONT_SANS}`, color: PAL.muted });
    ctx.restore();
  }

  // Right Side: Skiba Critical Mass & Partial Retention (Beats 2, 3, 4)
  drawCard(952, 96, 904, 804, {
    title: "Skiba Threshold M_S(eta, theta) & Secant Gravity",
    badge: "THM. 1 · UPWIND HJB",
    accent: st.bIdx >= 3 ? PAL.sage : PAL.vermilion,
    alpha: b2,
  });

  // Top sub-card: Total-exit & partial haircut comparative statics (Beats 2 & 3)
  drawRoundRect(984, 174, 840, 260, 12, PAL.sageSoft, PAL.sage, 1.8 * clamp(b2));
  drawText("Hazard Rate Shifts Critical Mass Up; Partial Retention Cushions M_S", 1012, 212, { font: `700 21px ${FONT_SANS}`, color: PAL.sage, alpha: b2 });
  drawTex("f_skiba", 1404, 294, 760, 74, b2);
  drawWrappedText(
    "For theta = 0 (total exit), r maps to r + eta analytically. For theta > 0, monotone upwind HJB checks (Richardson order p = 0.85-0.89) confirm higher theta lowers M_S.",
    1012, 366, 780, 26, { font: `400 18px ${FONT_SANS}`, color: PAL.ink, alpha: Math.max(b2, b3) }
  );

  // Bottom sub-card: Secant Criticality G_sec >= 1 vs F_0 cap (Beat 4)
  drawRoundRect(984, 464, 840, 404, 12, PAL.amberSoft, PAL.amber, 1.8 * clamp(b4));
  drawText("Hill Origin Flattening Requires Global Secant Criticality G_sec >= 1", 1012, 504, { font: `700 21px ${FONT_SANS}`, color: PAL.amber, alpha: b4 });
  drawTex("f_G_ge1", 1185, 616, 310, 110, b4);
  drawWrappedText("Standalone quality F_0 without feedback (kappa*g = 0) hits linear cap F_0/mu_0.", 1385, 566, 415, 28, { font: `500 19px ${FONT_SANS}`, color: PAL.ink, alpha: b4 });
  drawWrappedText("Crossing G_sec >= 1 above Skiba mass M_S unlocks upper steady-state takeoff.", 1385, 636, 415, 28, { font: `600 19px ${FONT_SANS}`, color: PAL.sage, alpha: b4 });

  const gx = 1030, gy = 766, gw = 740;
  drawRoundRect(gx, gy, gw * 0.45, 40, [8, 0, 0, 8], "rgba(180,67,44,0.22)", PAL.vermilion, 1.5);
  drawRoundRect(gx + gw * 0.45, gy, gw * 0.55, 40, [0, 8, 8, 0], "rgba(46,111,94,0.24)", PAL.sage, 1.5);
  drawText("M < M_S : Low Trap Basin", gx + gw * 0.225, gy + 26, { font: `700 16.5px ${FONT_SANS}`, color: PAL.vermilion, align: "center", alpha: b4 });
  drawText("M > M_S : Below-Cost Subsidy -> Flywheel", gx + gw * 0.725, gy + 26, { font: `700 16.5px ${FONT_SANS}`, color: PAL.sage, align: "center", alpha: b4 });
}

// Scene 3: Theorem 2 Theta-Resolvent, Coase, Kamke & Deterrence
function renderScene03(t, st) {
  const b0 = beatReveal(0, st.bIdx, st.bProg);
  const b1 = beatReveal(1, st.bIdx, st.bProg);
  const b2 = beatReveal(2, st.bIdx, st.bProg);
  const b3 = beatReveal(3, st.bIdx, st.bProg);
  const b4 = beatReveal(4, st.bIdx, st.bProg);

  // Top-Left Card: Coase Boundary (Beat 0)
  drawCard(64, 96, 876, 360, {
    title: "1. Asymmetric Coase Friction Gap",
    badge: "AXIOM A3",
    accent: PAL.cobalt,
    alpha: b0,
  });
  drawTex("f_coase", 215, 214, 240, 72, b0);
  drawWrappedText("Inside coordination friction (Phi_in) stays strictly below outside migration cost (Phi_out). Zero friction breaks retention on any dp > 0.", 360, 194, 540, 26, {
    font: `500 18px ${FONT_SANS}`, color: PAL.ink, alpha: b0,
  });
  drawRoundRect(94, 286, 816, 134, 10, PAL.cobaltSoft, "rgba(29,78,137,0.25)", 1);
  drawText("Retention Tolerance: dp <= Phi_out - Phi_in", 122, 332, { font: `700 22px ${FONT_MONO}`, color: PAL.cobalt, alpha: b0 });
  drawText("Endogenous state lock-in keeps switching costs higher outside the platform.", 122, 372, { font: `400 19px ${FONT_SANS}`, color: PAL.ink, alpha: b0 });

  // Bottom-Left Card: Theorem 2 Resolvent & Kamke Envelope (Beats 1, 2, 3)
  drawCard(64, 480, 876, 420, {
    title: "2. Theorem 2: Theta-Resolvent & Kamke Bound",
    badge: "LEAN SEC. 12",
    accent: PAL.sage,
    alpha: b1,
  });
  drawTex("f_resolvent", 502, 588, 800, 72, b1);
  drawWrappedText("Moat-only destruction (theta_M=0, theta_Q=1) keeps higher effective risk than exit, yet high eta reverses G0_eff below 1.", 98, 646, 800, 26, {
    font: `500 17.5px ${FONT_SANS}`, color: PAL.ink, alpha: Math.max(b1, b2),
  });
  drawRoundRect(94, 720, 816, 150, 10, PAL.amberSoft, PAL.amber, 1.3 * clamp(b3));
  drawTex("f_kamke", 502, 780, 770, 72, b3);
  drawText("Kamke comparison bounds congested HJB PV globally above by linear secant majorant.", 502, 844, {
    font: `600 17px ${FONT_SANS}`, color: PAL.amber, align: "center", alpha: b3,
  });

  // Top-Right Card: Forward-Integration Deterrence (Beat 4)
  drawCard(972, 96, 884, 360, {
    title: "3. Forward-Integration Deterrence Inequality",
    badge: "PROP. T4",
    accent: PAL.ink,
    alpha: b4,
  });
  drawTex("f_deter", 1414, 210, 760, 72, b4);
  const cols = [
    { k: "C_rep", l: "Replication Cost", c: PAL.vermilion, x: 1004 },
    { k: "C_switch", l: "Migration Penalty", c: PAL.cobalt, x: 1290 },
    { k: "L_order", l: "Wholesale Order Loss", c: PAL.sage, x: 1576 },
  ];
  cols.forEach((it) => {
    ctx.save();
    ctx.globalAlpha *= clamp(b4);
    drawRoundRect(it.x, 280, 252, 138, 10, PAL.soft, it.c, 1.5);
    drawText(it.k, it.x + 126, 326, { font: `700 24px ${FONT_MONO}`, color: it.c, align: "center" });
    drawText(it.l, it.x + 126, 368, { font: `500 18px ${FONT_SANS}`, color: PAL.ink, align: "center" });
    drawText("Downstream Shield", it.x + 126, 396, { font: `400 15px ${FONT_SANS}`, color: PAL.muted, align: "center" });
    ctx.restore();
  });

  // Bottom-Right Card: BRW Bargaining Share (Beat 4)
  drawCard(972, 480, 884, 420, {
    title: "4. Asymmetric BRW Bargaining Share",
    badge: "T4 & C5 · COLLAPSE COR.",
    accent: PAL.cobalt,
    alpha: b4,
  });
  drawTex("f_b_def", 1414, 598, 620, 88, b4);
  drawText("o_up: Upstream bypass | o_mid: Midstream option | rho: Supplier substitutability", 1414, 672, {
    font: `600 15px ${FONT_MONO}`, color: PAL.muted, align: "center", alpha: b4,
  });

  drawRoundRect(1004, 712, 820, 156, 12, PAL.vermilionSoft, PAL.vermilion, 1.8 * clamp(b4));
  drawText("STATELESS ROUTER COLLAPSE COROLLARY", 1032, 756, {
    font: `700 20px ${FONT_SANS}`, color: PAL.vermilion, alpha: b4,
  });
  drawText("When upstream bypass reaches o_up = 1 (no proprietary lock-in),", 1032, 798, {
    font: `600 20px ${FONT_SANS}`, color: PAL.ink, alpha: b4,
  });
  drawText("excess middleware bargaining surplus drops identically to zero.", 1032, 834, {
    font: `700 20px ${FONT_SANS}`, color: PAL.vermilion, alpha: b4,
  });
}

// Scene 4: Cases 1 & 2 - ByteDance vs AI Coding Squeeze
function renderScene04(t, st) {
  const b0 = beatReveal(0, st.bIdx, st.bProg);
  const b1 = beatReveal(1, st.bIdx, st.bProg);
  const b2 = beatReveal(2, st.bIdx, st.bProg);
  const b3 = beatReveal(3, st.bIdx, st.bProg);

  // Left Half: Case 1 - ByteDance Multi-Layer Outbidding (Beat 0)
  drawCard(64, 96, 868, 804, {
    title: "Case 1: Multi-Layer Cash-Flow Funnel",
    badge: "PROP. 3.7 · SUPERCRITICAL",
    accent: PAL.amber,
    alpha: b0,
  });
  drawText("ByteDance / Douyin Ecosystem", 96, 180, { font: `700 30px ${FONT_SERIF}`, color: PAL.amber, alpha: b0 });

  // Vertical Stack Architecture
  const layers = [
    { t: "Layer 3 · Indirect Surplus (R_extra > 0)", s: "In-app Live Commerce, Local Services & Brand Ads", y: 230, c: PAL.sage },
    { t: "Layer 2 · Shared Attention & Graph Mass M(t)", s: "Cross-session taste profile & creator network", y: 368, c: PAL.cobalt },
    { t: "Layer 1 · User Acquisition Subsidy", s: "Free content consumption outbids pure-SaaS CAC", y: 506, c: PAL.amber },
  ];
  layers.forEach((ly) => {
    ctx.save();
    ctx.globalAlpha *= clamp(b0);
    drawRoundRect(102, ly.y, 792, 108, 12, PAL.soft, ly.c, 2);
    drawText(ly.t, 128, ly.y + 42, { font: `700 22px ${FONT_SANS}`, color: ly.c });
    drawText(ly.s, 128, ly.y + 80, { font: `400 19px ${FONT_SANS}`, color: PAL.ink });
    ctx.restore();
  });
  drawArrow(498, 342, 498, 364, PAL.cobalt, 3, 10, b0);
  drawArrow(498, 480, 498, 502, PAL.amber, 3, 10, b0);

  drawRoundRect(102, 654, 792, 208, 12, PAL.amberSoft, PAL.amber, 1.5 * clamp(b0));
  drawTex("f_case_bd", 498, 728, 720, 70, b0);
  drawText("Single-layer tools cannot match multi-layer LTV bid ceiling r_v + R_extra.", 498, 818, {
    font: `600 20px ${FONT_SANS}`, color: PAL.ink, align: "center", alpha: b0,
  });

  // Right Half: Case 2 - AI Coding Wrapper Margin Squeeze (Beats 1, 2, 3)
  drawCard(968, 96, 888, 804, {
    title: "Case 2: AI Coding Wrappers vs. Model Labs",
    badge: "COR. 3.3(i) · MARGIN SQUEEZE",
    accent: PAL.vermilion,
    alpha: b1,
  });
  drawText("Upstream Model Labs Ship Native Agents", 1000, 180, { font: `700 30px ${FONT_SERIF}`, color: PAL.vermilion, alpha: b1 });

  // Flow diagram showing upstream squeeze
  drawRoundRect(1012, 232, 340, 118, 12, PAL.cobaltSoft, PAL.cobalt, 2 * clamp(b1));
  drawText("Upstream Model Labs", 1182, 278, { font: `700 22px ${FONT_SANS}`, color: PAL.cobalt, align: "center", alpha: b1 });
  drawText("Weights + Native CLI/IDE Agents", 1182, 314, { font: `400 17px ${FONT_SANS}`, color: PAL.muted, align: "center", alpha: b1 });

  drawRoundRect(1468, 232, 344, 118, 12, PAL.vermilionSoft, PAL.vermilion, 2 * clamp(b1));
  drawText("Thin Coding Wrappers", 1640, 278, { font: `700 22px ${FONT_SANS}`, color: PAL.vermilion, align: "center", alpha: b1 });
  drawText("C_rep -> 0 (Weeks to replicate)", 1640, 314, { font: `600 17px ${FONT_MONO}`, color: PAL.vermilion, align: "center", alpha: b1 });
  drawArrow(1356, 291, 1464, 291, PAL.vermilion, 3.5, 11, b1);

  // Beat 2: Local Code Repos -> o_up -> 1
  drawRoundRect(1012, 386, 800, 194, 12, PAL.soft, PAL.border, 1.5 * clamp(b2));
  drawText("Why Bypass Efficiency o_up Collapses Toward 1:", 1040, 428, { font: `700 22px ${FONT_SANS}`, color: PAL.ink, alpha: b2 });
  drawWrappedText(
    "Source repositories live locally on developer machines (Git, standard files) rather than inside a proprietary cloud state graph. Migration cost C_switch approaches zero.",
    1040, 468, 744, 30, { font: `400 20px ${FONT_SANS}`, color: PAL.muted, alpha: b2 }
  );

  // Beat 3: Multi-model routing -> b_mid* -> 0
  drawRoundRect(1012, 608, 800, 254, 12, PAL.vermilionSoft, PAL.vermilion, 2 * clamp(b3));
  drawTex("f_case_coding", 1412, 686, 680, 76, b3);
  drawText("Multi-model routing (rho -> 1) yields ZERO margin protection when o_up -> 1.", 1412, 774, {
    font: `700 21px ${FONT_SANS}`, color: PAL.vermilion, align: "center", alpha: b3,
  });
  drawText("User subscription dollars pass straight upstream to API token inference costs.", 1412, 816, {
    font: `500 19px ${FONT_SANS}`, color: PAL.ink, align: "center", alpha: b3,
  });
}

// Scene 5: Cases 3 & 4 - NVIDIA, Apple/Android Deterrence Flip & World Models
function renderScene05(t, st) {
  const b0 = beatReveal(0, st.bIdx, st.bProg);
  const b1 = beatReveal(1, st.bIdx, st.bProg);
  const b2 = beatReveal(2, st.bIdx, st.bProg);
  const b3 = beatReveal(3, st.bIdx, st.bProg);
  const b4 = beatReveal(4, st.bIdx, st.bProg);

  // 3 Clean Panoramic Vertical Columns across 1920px!
  // Col 1: NVIDIA CUDA + Jevons (Beats 0 & 1)
  drawCard(64, 96, 576, 804, {
    title: "Case 3: Compute Stack Fortress",
    badge: "FY16-FY25 10-K",
    accent: PAL.sage,
    alpha: b0,
  });
  drawText("NVIDIA + CUDA Ecosystem", 92, 178, { font: `700 28px ${FONT_SERIF}`, color: PAL.sage, alpha: b0 });
  drawWrappedText("Twenty years of CUDA kernels & tooling build huge Coase gap Phi_out >> Phi_in.", 92, 224, 520, 30, {
    font: `400 20px ${FONT_SANS}`, color: PAL.muted, alpha: b0,
  });

  // Mini accelerating sparkline (Beat 1)
  drawRoundRect(92, 314, 520, 260, 12, PAL.soft, PAL.border, 1.2 * clamp(b1));
  const bars = [3.0, 4.1, 5.7, 7.2, 6.8, 10.4, 17.5, 15.4, 44.3, 97.9]; // GP in $B FY16-FY25
  bars.forEach((val, idx) => {
    const bx = 114 + idx * 48;
    const bh = clamp(b1) * (val / 98) * 185;
    drawRoundRect(bx, 540 - bh, 34, bh, [4, 4, 0, 0], idx >= 7 ? PAL.sage : PAL.cobalt);
  });
  drawText("Audited Gross Profit: $3.03B -> $97.86B", 352, 352, { font: `700 20px ${FONT_SANS}`, color: PAL.sage, align: "center", alpha: b1 });
  drawText("32.31x Multiplier | 47.1% CAGR | R2_exp = 0.970", 352, 562, { font: `600 15px ${FONT_MONO}`, color: PAL.muted, align: "center", alpha: b1 });

  drawRoundRect(92, 608, 520, 250, 12, PAL.sageSoft, PAL.sage, 1.5 * clamp(b1));
  drawTex("f_case_nvda", 352, 692, 470, 74, b1);
  drawWrappedText("Falling $/FLOP + ecosystem mass drives convex margin expansion (60.5% -> 75.0%).", 114, 780, 476, 28, {
    font: `500 19px ${FONT_SANS}`, color: PAL.ink, alpha: b1,
  });

  // Col 2: Apple/Android Deterrence Flip (Beats 2 & 3)
  drawCard(672, 96, 576, 804, {
    title: "Case 4a: Deterrence Flip Shock",
    badge: "GARTNER 2009-13",
    accent: PAL.cobalt,
    alpha: b2,
  });
  drawText("Apple Active Base vs. Android", 700, 178, { font: `700 28px ${FONT_SERIF}`, color: PAL.cobalt, alpha: b2 });
  drawWrappedText("Apple anchors downstream services on 2.35B active devices (o_up << 1). Earlier, closed OS stacks insulated incumbents with massive C_rep.", 700, 224, 520, 28, {
    font: `400 19px ${FONT_SANS}`, color: PAL.muted, alpha: b2,
  });

  // Android share surge chart (Beat 3)
  drawRoundRect(700, 344, 520, 240, 12, PAL.soft, PAL.border, 1.2 * clamp(b3));
  const andShares = [
    { y: "2009", v: 3.9 }, { y: "2010", v: 22.7 }, { y: "Q4'11", v: 50.9 }, { y: "Q4'12", v: 69.7 }, { y: "2013", v: 78.4 },
  ];
  andShares.forEach((pt, idx) => {
    const px = 755 + idx * 96;
    const h = clamp(b3) * (pt.v / 85) * 145;
    drawRoundRect(px - 22, 540 - h, 44, h, [6, 6, 0, 0], idx >= 2 ? PAL.cobalt : PAL.muted);
    drawText(`${pt.v}%`, px, 532 - h, { font: `700 15px ${FONT_MONO}`, color: PAL.ink, align: "center", alpha: b3 });
    drawText(pt.y, px, 566, { font: `600 14px ${FONT_MONO}`, color: PAL.muted, align: "center", alpha: b3 });
  });
  drawText("Android Global OS Share Shock (dC < 0)", 960, 376, { font: `700 19px ${FONT_SANS}`, color: PAL.cobalt, align: "center", alpha: b3 });

  drawRoundRect(700, 608, 520, 250, 12, PAL.cobaltSoft, PAL.cobalt, 1.5 * clamp(b3));
  drawTex("f_case_android", 960, 692, 470, 74, b3);
  drawWrappedText("Open-source Android collapsed C_rep, flipping Prop. 3.9 and letting Samsung take #1 handset share.", 722, 774, 476, 28, {
    font: `500 19px ${FONT_SANS}`, color: PAL.ink, alpha: b3,
  });

  // Col 3: AI Video & World Model Endgame (Beat 4)
  drawCard(1280, 96, 576, 804, {
    title: "Case 4b: Video & World Models",
    badge: "SEC. 6 ARCHETYPES",
    accent: PAL.amber,
    alpha: b4,
  });
  drawText("Three Surviving Supercritical Hubs", 1308, 178, { font: `700 28px ${FONT_SERIF}`, color: PAL.amber, alpha: b4 });
  const hubs = [
    { h: "I. Compute & Physics Runtimes", d: "Deterministic solvers & CUDA kernels (Phi_out >> Phi_in)", c: PAL.cobalt, y: 232 },
    { h: "II. Stateful Scene & Compliance Hubs", d: "Persistent 3D graphs & enterprise audit state (o_up << 1)", c: PAL.sage, y: 374 },
    { h: "III. Multi-Layer Consumer Funnels", d: "Indirect ad & marketplace LTV (R_extra > 0)", c: PAL.amber, y: 516 },
  ];
  hubs.forEach((hb) => {
    ctx.save();
    ctx.globalAlpha *= clamp(b4);
    drawRoundRect(1308, hb.y, 520, 118, 12, PAL.soft, hb.c, 1.8);
    drawText(hb.h, 1330, hb.y + 44, { font: `700 21px ${FONT_SANS}`, color: hb.c });
    drawWrappedText(hb.d, 1330, hb.y + 76, 476, 26, { font: `400 18px ${FONT_SANS}`, color: PAL.ink });
    ctx.restore();
  });
  drawRoundRect(1308, 668, 520, 190, 12, PAL.sageSoft, PAL.sage, 1.5 * clamp(b4));
  drawTex("f_case_video", 1568, 738, 475, 68, b4);
  drawText("Models commoditize when downstream owns state!", 1568, 822, {
    font: `700 20px ${FONT_SANS}`, color: PAL.sage, align: "center", alpha: b4,
  });
}

// Scene 6: Theorem 3 Budget-Constrained Two-Layer Dichotomy & Classical Effects
function renderScene06(t, st) {
  const b0 = beatReveal(0, st.bIdx, st.bProg);
  const b1 = beatReveal(1, st.bIdx, st.bProg);
  const b2 = beatReveal(2, st.bIdx, st.bProg);
  const b3 = beatReveal(3, st.bIdx, st.bProg);

  // Top Central Anchor Formula Banner (Beat 0)
  drawCard(64, 96, 1792, 166, {
    title: "Theorem 3: Exact Global Dichotomy for Budget Allocation (theta_1 in [0, 1])",
    badge: "SECTION 3.4 · LEAN 13 THMS",
    accent: PAL.cobalt,
    alpha: b0,
  });
  drawTex("f_thm3_dichot", 540, 206, 860, 88, b0);
  drawWrappedText(
    "Diversification outperforms corner focus iff cross-spillover s = sqrt(c12 * c21) strictly exceeds the strongest standalone growth g1.",
    1000, 178, 820, 32, { font: `500 21px ${FONT_SERIF}`, color: PAL.ink, alpha: b0 }
  );

  // 3 Unification Cards Side-by-Side (Beats 1, 2, 3)
  const cards = [
    {
      title: "1. Focus vs. Dilution",
      badge: "THM. 3(A)-(B)",
      sub: "Curvature vs. Boundary (Beat 1)",
      tex: "f_eff_net",
      thm: "Thm. 3(a)-(b) · budget_focus_beats_diversification",
      body: "For c < g1*g2, rho(theta_1) is strictly convex. Even in the concave band sqrt(g1*g2) < s <= g1, boundary slope stays positive so focus theta_1*=1 wins.",
      col: PAL.vermilion,
      bg: PAL.vermilionSoft,
      rev: b1,
      x: 64,
    },
    {
      title: "2. Diversified Ignition",
      badge: "THM. 3(C)",
      sub: "Conjunctive Takeoff (Beat 2)",
      tex: "f_eff_scale",
      thm: "Thm. 3(c) · budget_diversified_ignition_iff",
      body: "When two standalone subcritical layers (g1, g2 < 1) share strong spillover s >= 1 + sqrt((1-g1)(1-g2)), optimal splitting lifts ecosystem rho* >= 1.",
      col: PAL.sage,
      bg: PAL.sageSoft,
      rev: b2,
      x: 672,
    },
    {
      title: "3. Cycles & Classic Scale",
      badge: "THM. 3(D) & T2",
      sub: "Real vs. Complex Spectrum (Beat 3)",
      tex: "f_eff_matthew",
      thm: "Thm. 3(d) · cyclic_3x3_metzler_factorization",
      body: "While 2-layer cooperative matrices remain purely real, 3-node cycles trigger complex eigenvalues (-3r^2 < 0). Network & scale fold cleanly into G0 and share rivalry.",
      col: PAL.amber,
      bg: PAL.amberSoft,
      rev: b3,
      x: 1280,
    },
  ];

  cards.forEach((cd) => {
    drawCard(cd.x, 290, 576, 610, {
      title: cd.title,
      badge: cd.badge,
      accent: cd.col,
      alpha: cd.rev,
    });
    drawText(cd.sub, cd.x + 28, 374, { font: `700 20px ${FONT_SANS}`, color: cd.col, alpha: cd.rev });
    drawRoundRect(cd.x + 28, 408, 520, 146, 12, cd.bg, cd.col, 1.5 * clamp(cd.rev));
    drawTex(cd.tex, cd.x + 288, 481, 480, 96, cd.rev);
    drawWrappedText(cd.body, cd.x + 28, 596, 520, 32, { font: `400 19.5px ${FONT_SANS}`, color: PAL.ink, alpha: cd.rev });
    drawRoundRect(cd.x + 28, 814, 520, 56, 8, PAL.soft, PAL.border, 1);
    drawText(cd.thm, cd.x + 288, 848, { font: `700 11px ${FONT_MONO}`, color: cd.col, align: "center", alpha: cd.rev });
  });
}

// Scene 7: Mechanized Lean 4 Audit & 82-Firm Empirical SEC Verdict (ending hold)
function renderScene07(t, st) {
  const b0 = beatReveal(0, st.bIdx, st.bProg);
  const b1 = beatReveal(1, st.bIdx, st.bProg);
  const b2 = beatReveal(2, st.bIdx, st.bProg);
  const b3 = beatReveal(3, st.bIdx, st.bProg);

  const isEndingHold = st.bIdx === st.beatCount - 1 && t > st.speechEnd;
  const chromeFade = isEndingHold ? clamp(1 - (t - st.speechEnd) / 0.35) : 1;

  // Left: Lean 4 Kernel Audit Card (Beat 0)
  drawCard(64, 96, 868, 540, {
    title: "Mechanized Verification in Lean 4.36.0",
    badge: "ZERO SORRY · ZERO MATHLIB",
    accent: PAL.cobalt,
    alpha: b0,
  });
  const stats = [
    { val: "171", lbl: "Total Lean 4 Declarations", col: PAL.cobalt },
    { val: "84", lbl: "#print axioms Audited", col: PAL.sage },
    { val: "82", lbl: "Axiom-Free Parametric Proofs", col: PAL.amber },
    { val: "Rat", lbl: "Ordered-Field Consistency", col: PAL.sage },
  ];
  stats.forEach((s, idx) => {
    const col = idx % 2;
    const row = Math.floor(idx / 2);
    const sx = 96 + col * 412;
    const sy = 178 + row * 124;
    ctx.save();
    ctx.globalAlpha *= clamp(b0);
    drawRoundRect(sx, sy, 392, 104, 12, PAL.soft, PAL.border, 1.4);
    drawText(s.val, sx + 22, sy + 56, { font: `700 36px ${FONT_MONO}`, color: s.col });
    drawText(s.lbl, sx + 106, sy + 52, { font: `600 16px ${FONT_SANS}`, color: PAL.ink });
    drawText("Lemma 1, Thms 2-3 & C1-C5", sx + 106, sy + 78, { font: `500 13px ${FONT_MONO}`, color: PAL.muted });
    ctx.restore();
  });
  drawRoundRect(96, 444, 804, 158, 12, PAL.cobaltSoft, PAL.cobalt, 1.5 * clamp(b0));
  drawTex("f_rat", 498, 502, 740, 62, b0);
  drawText("Parametric theorems use [] or [propext]; zero Classical.choice or external Mathlib.", 498, 574, {
    font: `600 17px ${FONT_SANS}`, color: PAL.cobalt, align: "center", alpha: b0,
  });

  // Right: Empirical SEC 82-Firm Panel Validation (Beats 1 & 2)
  drawCard(968, 96, 888, 540, {
    title: "82-Firm Post-ASC 606 SEC EDGAR Panel (2,317 Qtrs)",
    badge: "MODULE A + MODULE B",
    accent: PAL.sage,
    alpha: b1,
  });
  const rows = [
    { e: "Mod. A · YoY HPJ", reg: "Billings B=Q+dM", mult: "kappa=+0.078", fit: "p=0.012 | rho=0.861 [0.66, 0.97]", c: PAL.cobalt, rev: b1 },
    { e: "Mod. A · Paired TY", reg: "H0: g_Q == g_B", mult: "p = 0.005", fit: "ASC 606 amortization separation", c: PAL.amber, rev: b1 },
    { e: "Mod. B · Base Tri.", reg: "Exp x LowBuffer", mult: "-2.81 pp", fit: "WCB p=0.009 (48/48 < 0)", c: PAL.vermilion, rev: b2 },
    { e: "Mod. B · Controls", reg: "+Usage/SMB/OpM", mult: "Suggestive", fit: "WCB p=0.132 | M* <= 1e-4", c: PAL.muted, rev: b2 },
    { e: "Distress + App. C", reg: "CHGG/YEXT/VERI", mult: "3/25 vs 0/57", fit: "Fisher p=0.026 | GSADF p=0.25", c: PAL.sage, rev: b2 },
  ];
  rows.forEach((r, idx) => {
    const ry = 186 + idx * 84;
    ctx.save();
    ctx.globalAlpha *= clamp(r.rev);
    drawRoundRect(1000, ry, 824, 68, 10, PAL.soft, r.c, 1.4);
    drawText(r.e, 1018, ry + 41, { font: `700 16.5px ${FONT_SANS}`, color: PAL.ink });
    drawText(r.reg, 1196, ry + 41, { font: `600 14.5px ${FONT_SANS}`, color: r.c });
    drawText(r.mult, 1425, ry + 41, { font: `700 16.5px ${FONT_MONO}`, color: r.c, align: "center" });
    drawText(r.fit, 1808, ry + 41, { font: `500 13.2px ${FONT_MONO}`, color: PAL.muted, align: "right" });
    ctx.restore();
  });

  // Bottom Full-Width Ending Card (Beat 3 + Hold)
  drawCard(64, 664, 1792, 236, {
    title: "Strategic Verdict: Critical-Mass Discipline & Expansion Threshold",
    badge: "VERIFIED VERDICT",
    accent: PAL.sage,
    alpha: b3,
  });
  drawRoundRect(96, 744, 836, 124, 12, PAL.sageSoft, PAL.sage, 1.8 * clamp(b3));
  drawText("1. Clear M_S(eta, theta) via Retained State theta", 124, 792, { font: `700 22.5px ${FONT_SANS}`, color: PAL.sage, alpha: b3 });
  drawText("Subsidize below cost only when kappa * psi > 1/alpha clears durable critical mass.", 124, 834, { font: `400 18.5px ${FONT_SANS}`, color: PAL.ink, alpha: b3 });

  drawRoundRect(988, 744, 836, 124, 12, PAL.cobaltSoft, PAL.cobalt, 1.8 * clamp(b3));
  drawText("2. Focus Layer 1 Until Cross-Spillover s > g_1", 1016, 792, { font: `700 22.5px ${FONT_SANS}`, color: PAL.cobalt, alpha: b3 });
  drawText("Separate Implied Billings from GAAP amortization before expanding to Layer 2.", 1016, 834, { font: `400 18.5px ${FONT_SANS}`, color: PAL.ink, alpha: b3 });

  return { chromeFade };
}

// ---------------- Frame Orchestrator ----------------
function drawFrame(t) {
  if (!timeline) return;
  const st = getStateAt(t);
  drawBackground(t);

  const isFinalBeat = st.sIdx === timeline.scenes.length - 1 && st.bIdx === st.beatCount - 1;
  let res = { chromeFade: 1 };
  switch (st.sIdx) {
    case 0: renderScene01(t, st); break;
    case 1: renderScene02(t, st); break;
    case 2: renderScene03(t, st); break;
    case 3: renderScene04(t, st); break;
    case 4: renderScene05(t, st); break;
    case 5: renderScene06(t, st); break;
    default: res = renderScene07(t, st) || { chromeFade: 1 }; break;
  }

  const chromeAlpha = isFinalBeat ? (res.chromeFade ?? 1) : 1;
  drawTopChrome(st, t, timeline.scenes.length, chromeAlpha);

  const subFade = !isFinalBeat || t <= st.speechEnd ? 1 : clamp(1 - (t - st.speechEnd) / 0.28);
  if (st.activeClauseText && subFade > 0.02) {
    drawCaptions(st.activeClauseText, subFade);
  }
  drawFooterBar(t, timeline.total_duration, chromeAlpha);
}

// ---------------- Resource Loader & WebCodecs Encoder ----------------
function loadImage(url) {
  return new Promise((resolve, reject) => {
    const img = new Image();
    img.onload = () => resolve(img);
    img.onerror = () => reject(new Error(`Failed to load ${url}`));
    img.src = url;
  });
}

async function initResources() {
  const resp = await fetch("./timeline.json");
  timeline = await resp.json();
  await Promise.all(
    TEX_KEYS.map(async (k) => {
      texImgs[k] = await loadImage(`./assets/tex/${k}.png`);
    })
  );
}

function resolveMuxerCodec(codec) {
  if (codec.startsWith("hvc") || codec.startsWith("hev")) return "hevc";
  if (codec.startsWith("vp09") || codec.startsWith("vp9")) return "vp9";
  if (codec.startsWith("vp8")) return "vp8";
  if (codec.startsWith("av01")) return "av1";
  return "avc";
}

async function encodeAll({
  duration,
  fps = 30,
  codec = "avc1.640028",
  width = W,
  height = H,
  bitrate = 8000000,
  hardware = true,
  startFrame = 0,
  endFrame = null,
} = {}) {
  if (typeof VideoEncoder === "undefined") {
    throw new Error("WebCodecs VideoEncoder is not available");
  }
  const startWall = performance.now();
  const totalFrames = Math.ceil(duration * fps);
  const stopFrame = endFrame != null ? Math.min(totalFrames, endFrame) : totalFrames;
  const frameDurationUs = Math.round(1_000_000 / fps);
  const hwModes = hardware
    ? ["prefer-hardware", "no-preference", "prefer-software"]
    : ["no-preference", "prefer-software"];
  const candidates = [codec, "avc1.640028", "avc1.4d002a", "avc1.4d0028", "avc1.42001f", "vp09.00.10.08"];
  const codecList = [...new Set(candidates.filter(Boolean))];

  let chosenCodec = null;
  let chosenHw = null;
  for (const cand of codecList) {
    for (const mode of hwModes) {
      const cfg = {
        codec: cand, width, height, bitrate, framerate: fps,
        hardwareAcceleration: mode, latencyMode: "quality",
      };
      if (cand.startsWith("avc1")) cfg.avc = { format: "avc" };
      try {
        const sup = await VideoEncoder.isConfigSupported(cfg);
        if (sup && sup.supported) {
          chosenCodec = cand;
          chosenHw = mode;
          break;
        }
      } catch {
        /* try next */
      }
    }
    if (chosenCodec) break;
  }
  if (!chosenCodec || !chosenHw) {
    throw new Error(`No supported WebCodecs config for ${width}x${height}@${fps}`);
  }

  const muxerCodec = resolveMuxerCodec(chosenCodec);
  const muxer = new Muxer({
    target: new ArrayBufferTarget(),
    video: { codec: muxerCodec, width, height, frameRate: fps },
    fastStart: "in-memory",
    firstTimestampBehavior: "strict",
  });

  let encodeError = null;
  const encoder = new VideoEncoder({
    output: (chunk, meta) => muxer.addVideoChunk(chunk, meta),
    error: (err) => {
      encodeError = err instanceof Error ? err : new Error(String(err));
    },
  });

  const encCfg = {
    codec: chosenCodec, width, height, bitrate, framerate: fps,
    hardwareAcceleration: chosenHw, latencyMode: "quality",
  };
  if (chosenCodec.startsWith("avc1")) encCfg.avc = { format: "avc" };
  encoder.configure(encCfg);

  const gopFrames = Math.max(1, fps * 2);
  let encodedCount = 0;

  for (let f = startFrame; f < stopFrame; f++) {
    if (encodeError) throw encodeError;
    const t = Math.min(duration - 0.001, f / fps);
    drawFrame(t);
    const vf = new VideoFrame(canvas, {
      timestamp: encodedCount * frameDurationUs,
      duration: frameDurationUs,
    });
    encoder.encode(vf, { keyFrame: encodedCount === 0 || encodedCount % gopFrames === 0 });
    vf.close();
    encodedCount++;
    if (encoder.encodeQueueSize > 24) {
      await encoder.flush();
    }
  }

  if (encodeError) throw encodeError;
  await encoder.flush();
  if (encodeError) throw encodeError;
  encoder.close();
  muxer.finalize();

  return {
    buffer: muxer.target.buffer,
    encodeSeconds: (performance.now() - startWall) / 1000,
    frames: encodedCount,
    codec: chosenCodec,
    hardwareAcceleration: chosenHw,
  };
}

await initResources();
drawFrame(0);

window.__render = {
  duration: timeline.total_duration,
  getDuration: () => timeline.total_duration,
  getMeta: () => ({ width: W, height: H, title: timeline.title }),
  seek: (t) => drawFrame(t),
  renderFrame: (t) => drawFrame(t),
  encodeAll,
};
