import http from "node:http";
import fs from "node:fs";
import path from "node:path";
import { createRequire } from "node:module";

const req = createRequire(
  path.resolve("agent_main_local/skills/content-to-video/chrome_renderer/render.js")
);
const puppeteer = req("puppeteer-core");

const MIME = {
  ".html": "text/html; charset=utf-8",
  ".css": "text/css; charset=utf-8",
  ".js": "text/javascript; charset=utf-8",
  ".svg": "image/svg+xml",
  ".woff2": "font/woff2",
  ".woff": "font/woff",
  ".ttf": "font/ttf",
  ".png": "image/png",
  ".pdf": "application/pdf",
};

const ROOT = path.resolve("business-gravity-field");
const server = http.createServer((reqObj, res) => {
  const urlPath = decodeURIComponent((reqObj.url || "/").split("?")[0]);
  const fp = path.join(ROOT, urlPath === "/" ? "/paper/arxiv_print.html" : urlPath);
  if (!fp.startsWith(ROOT) || !fs.existsSync(fp) || fs.statSync(fp).isDirectory()) {
    res.writeHead(404);
    res.end("Not found");
    return;
  }
  const ext = path.extname(fp).toLowerCase();
  res.writeHead(200, { "Content-Type": MIME[ext] || "application/octet-stream" });
  fs.createReadStream(fp).pipe(res);
});

await new Promise((r) => server.listen(0, "127.0.0.1", r));
const port = server.address().port;

const browser = await puppeteer.launch({
  executablePath: "/Applications/Google Chrome.app/Contents/MacOS/Google Chrome",
  headless: "new",
  args: ["--no-sandbox", "--disable-gpu"],
});

try {
  const page = await browser.newPage();
  await page.goto(`http://127.0.0.1:${port}/paper/arxiv_print.html`, { waitUntil: "networkidle0" });
  await page.waitForFunction("window.__katexReady === true", { timeout: 15000 });
  await new Promise((r) => setTimeout(r, 400));
  const outPdf = path.join(ROOT, "paper/business_gravity_field_paper.pdf");
  await page.pdf({
    path: outPdf,
    format: "Letter",
    printBackground: true,
    displayHeaderFooter: true,
    headerTemplate: `<div style="font-size:7.5pt;color:#6B7280;width:100%;text-align:right;padding-right:0.78in;font-family:STIXGeneral,Georgia,serif;">Shan (2026) &middot; Business Gravity Field Theory (Lean 4.36.0 Verified)</div>`,
    footerTemplate: `<div style="font-size:8pt;color:#4B5563;width:100%;text-align:center;font-family:STIXGeneral,Georgia,serif;">Page <span class="pageNumber"></span> of <span class="totalPages"></span></div>`,
    margin: { top: "0.78in", bottom: "0.82in", left: "0.78in", right: "0.78in" },
  });
  fs.copyFileSync(outPdf, path.join(ROOT, "site/business_gravity_field_paper.pdf"));
  console.log("WROTE PDF:", outPdf);

  // Also capture desktop HTML screenshot for visual QA
  await page.setViewport({ width: 1360, height: 900, deviceScaleFactor: 2 });
  await page.goto(`http://127.0.0.1:${port}/paper/business_gravity_field_paper.html`, { waitUntil: "networkidle0" });
  await page.waitForFunction("window.__katexReady === true", { timeout: 15000 });
  await new Promise((r) => setTimeout(r, 300));
  await page.screenshot({ path: "/tmp/bgf_paper_html_top.png" });
  await page.evaluate(() => window.scrollTo(0, 2600));
  await new Promise((r) => setTimeout(r, 200));
  await page.screenshot({ path: "/tmp/bgf_paper_html_mid.png" });
} finally {
  await browser.close();
  server.close();
}
