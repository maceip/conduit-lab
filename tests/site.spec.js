// End-to-end checks for the CONDUIT verified-browser GitHub Pages site.
// Every live metric must equal browser/ratchet.json and data/stats.json — zero hand-typed
// numbers, explicit errors on missing telemetry, verified interactive controls and layout geometry.
const { test, expect } = require("@playwright/test");
const fs = require("fs");
const path = require("path");

const root = path.join(__dirname, "..");
const ratchet = JSON.parse(fs.readFileSync(path.join(root, "browser", "ratchet.json"), "utf8"));
const stats = JSON.parse(fs.readFileSync(path.join(root, "data", "stats.json"), "utf8"));
const totals = ratchet.totals;
const totalTrusted = Object.values(totals.trusted).reduce((a, b) => a + b, 0);
const totalDiffCases = ratchet.test262_suites.reduce(
  (acc, s) => acc + (typeof s.differential_cases === "number" ? s.differential_cases : 0),
  0
);

test("built HTML, app JS, and site source contain no hard-coded ratchet results", async () => {
  const html = fs.readFileSync(path.join(root, "dist", "index.html"), "utf8");
  const workbenchHtml = fs.readFileSync(path.join(root, "dist", "workbench.html"), "utf8");
  const assetsDir = path.join(root, "dist", "assets");
  const appJsFiles = fs
    .readdirSync(assetsDir)
    .filter((f) => f.endsWith(".js") && !f.startsWith("vendor-"))
    .map((f) => ({ name: `dist/assets/${f}`, text: fs.readFileSync(path.join(assetsDir, f), "utf8") }));
  expect(appJsFiles.length, "app JS bundle must exist").toBeGreaterThan(0);

  const srcDir = path.join(root, "site", "src");
  const walkSrc = (dir) =>
    fs.readdirSync(dir, { withFileTypes: true }).flatMap((ent) => {
      const full = path.join(dir, ent.name);
      return ent.isDirectory() ? walkSrc(full) : [{ name: path.relative(root, full), text: fs.readFileSync(full, "utf8") }];
    });
  const checkedFiles = [
    { name: "dist/index.html", text: html },
    { name: "dist/workbench.html", text: workbenchHtml },
    ...appJsFiles,
    ...walkSrc(srcDir),
  ];

  const forbidden = [
    String(totals.verified),
    totals.verified.toLocaleString("en-US"),
    String(totals.verify_seconds),
    String(totals.source_lines),
    totals.source_lines.toLocaleString("en-US"),
  ];
  for (const v of forbidden) {
    for (const file of checkedFiles) {
      expect(file.text, `${file.name} must not contain hard-coded ${v}`).not.toContain(v);
    }
  }
});

test("scoreboard renders live proof & differential totals and enforces adjacent pill density <= 2", async ({ page }) => {
  await page.goto("/");
  await expect(page.getByTestId("stat-verified queries")).toHaveText(totals.verified.toLocaleString("en-US"));
  await expect(page.getByTestId("stat-trusted items")).toHaveText(String(totalTrusted));
  await expect(page.getByTestId("stat-re-verify time")).toHaveText(`${totals.verify_seconds}s`);
  await expect(page.getByTestId("stat-differential cases")).toHaveText(
    totalDiffCases.toLocaleString("en-US")
  );
  await expect(page.getByTestId("ratchet-stats")).toContainText(`verus ${ratchet.verus}`);
  await expect(page.getByTestId("ratchet-stats")).toContainText(ratchet.inputs_sha256.slice(0, 8));
  await expect(page.getByTestId("ratchet-stats")).toContainText(
    `${totals.functions_by_mode.exec.toLocaleString("en-US")} exec · ${totals.functions_by_mode.proof.toLocaleString("en-US")} proof fns`
  );
  await expect(page.getByTestId("inputs-digest")).toHaveText(ratchet.inputs_sha256.slice(0, 12));
  await expect(page.getByTestId("load-error")).toHaveCount(0);

  // Label density check: provenance pill stack must stay <= 2 adjacent pills
  const pillCount = await page.getByTestId("provenance-pills").locator(".ch-digest-pill").count();
  expect(pillCount, "adjacent provenance pills must be <= 2").toBeLessThanOrEqual(2);

  // Verify verus revision text is not clipped horizontally inside its digest pill
  const verusClipped = await page
    .getByTestId("provenance-pills")
    .locator(".ch-digest-left")
    .first()
    .evaluate((el) => el.scrollWidth - el.clientWidth);
  expect(verusClipped, "verus revision pill must not clip").toBeLessThanOrEqual(2);
});

test("unified hero renders turboprop + diagonal maglev viaduct behind translucent liquid glass, with zero standalone isometric plates in body", async ({
  page,
}) => {
  await page.goto("/");
  await expect(page.locator("img")).toHaveCount(0);
  await expect(page.locator(".ch-inkwork-frame")).toHaveCount(0);

  // 1. Ambient hero backdrop: zero header, zero buttons, zero labels, behind translucent liquid-glass card
  const heroBg = page.getByTestId("hero-turboprop-bg");
  await expect(heroBg).toBeVisible();
  await expect(heroBg.locator(".ch-plate-header")).toHaveCount(0);
  await expect(heroBg.locator("button")).toHaveCount(0);

  const bgFrame = heroBg.frameLocator("iframe.ch-hero-backdrop-frame");
  await expect(bgFrame.locator("html")).toHaveAttribute("data-theme", "obsidian");
  await expect(bgFrame.locator("html")).toHaveAttribute("data-ambient", "1");
  await expect(bgFrame.locator("canvas")).toBeVisible();
  await expect(bgFrame.locator(".callout")).toHaveCount(0);
  await expect(bgFrame.locator("button")).toHaveCount(0);

  const glassStyle = await page.getByTestId("hero-glass").evaluate((el) => {
    const cs = getComputedStyle(el);
    return {
      backdrop: cs.backdropFilter || cs.webkitBackdropFilter || "",
      bgImage: cs.backgroundImage || "",
    };
  });
  expect(glassStyle.backdrop).toContain("blur(");
  expect(glassStyle.bgImage).toContain("0.24");

  // Verify clean shorter Hero (zero flowchart/treemap in hero), centered Maglev, grounded cutaway turboprop,
  // and BrowserPipeline + BrowserAnatomyTreemap rendered AFTER #how-proofs-work
  for (const vw of [800, 850, 1080, 1280, 1440]) {
    await page.setViewportSize({ width: vw, height: 820 });
    await expect
      .poll(async () => {
        const propDebug = await bgFrame
          .locator("html")
          .evaluate(() => window.__conduitPropDebug || null);
        const maglevDebug = await bgFrame
          .locator("html")
          .evaluate(() => window.__conduitMaglevDebug || null);
        const layoutOk = await page.evaluate(() => {
          const hero = document.querySelector('[data-testid="lede"]')?.getBoundingClientRect();
          const intro = document.querySelector('[data-testid="proof-intro"]')?.getBoundingClientRect();
          const flow = document.querySelector('[data-testid="browser-flowchart"]')?.getBoundingClientRect();
          const tmap = document.querySelector('[data-testid="browser-treemap"]')?.getBoundingClientRect();
          if (!hero || !intro || !flow || !tmap) return false;
          return (
            hero.height < 530 &&
            hero.bottom < intro.top &&
            intro.bottom <= flow.top + 2 &&
            intro.bottom <= tmap.top + 2 &&
            Math.abs(tmap.top - flow.top) <= 6 &&
            tmap.left >= flow.right - 1
          );
        });
        if (!propDebug || !maglevDebug || !layoutOk) return false;
        const groundedOnFloor =
          Math.abs(propDebug.worldBaseY - propDebug.floorY) < 0.01 &&
          propDebug.zView < propDebug.railZView - 5 &&
          propDebug.topBladeScreenPy > 30 &&
          propDebug.baseScreenPy < propDebug.pageHeight - 4 &&
          propDebug.hubScreenPx > propDebug.modalRightPx;
        return (
          propDebug.pageWidth === vw &&
          groundedOnFloor &&
          maglevDebug.pageWidth === vw &&
          maglevDebug.centerScreenPx > vw * 0.40 &&
          maglevDebug.centerScreenPx < vw * 0.64 &&
          maglevDebug.noseZView < 54
        );
      })
      .toBe(true);
  }
  await page.setViewportSize({ width: 1280, height: 820 });

  // Verify Browser Anatomy Treemap starts 2-column alongside BrowserPipelinePanel, then shrinks to 1 column (vjs on top, others stacked below) when scrolled down to Evolving Verification Process Components / crates-table
  await page.getByTestId("pipeline-slot").scrollIntoViewIfNeeded();
  await expect(page.getByTestId("browser-treemap")).toHaveAttribute("data-compact", "false");
  const topWidth = await page.getByTestId("browser-treemap").evaluate((el) => el.getBoundingClientRect().width);
  expect(topWidth).toBeGreaterThan(280);

  await page.getByTestId("crates-table").scrollIntoViewIfNeeded();
  await page.evaluate(() => window.scrollBy(0, 120));
  await expect(page.getByTestId("browser-treemap")).toHaveAttribute("data-compact", "true");

  const stickyState = await page.evaluate(() => {
    const tmap = document.querySelector('[data-testid="browser-treemap"]').getBoundingClientRect();
    const crates = document.querySelector('[data-testid="crates-table"]').getBoundingClientRect();
    const honesty = document.querySelector('[data-testid="honesty-card"]').getBoundingClientRect();
    const vjs = document.querySelector('[data-testid="treemap-cell-vjs"]').getBoundingClientRect();
    const others = ["webidl", "vwasm", "webauthn", "vurl", "kernel", "html_css", "net", "dawn", "sandbox"].map((id) =>
      document.querySelector(`[data-testid="treemap-cell-${id}"]`).getBoundingClientRect()
    );
    return {
      tmapTop: tmap.top,
      tmapWidth: tmap.width,
      nonOverlappingCrates: crates.right <= tmap.left + 1,
      nonOverlappingHonesty: honesty.right <= tmap.left + 1,
      allBelowVjsSingleCol: others.every(
        (r) => r.top >= vjs.bottom - 1 && Math.abs(r.left - vjs.left) <= 2 && Math.abs(r.width - vjs.width) <= 2
      ),
    };
  });
  expect(stickyState.tmapTop).toBeGreaterThanOrEqual(60);
  expect(stickyState.tmapTop).toBeLessThanOrEqual(76);
  expect(stickyState.tmapWidth, "shrunk 1-col treemap must narrow significantly").toBeLessThan(205);
  expect(stickyState.nonOverlappingCrates, "sticky treemap must never overlap crates-table").toBe(true);
  expect(stickyState.nonOverlappingHonesty, "sticky treemap must never overlap Evolving Verification Process Components").toBe(true);
  expect(stickyState.allBelowVjsSingleCol, "shrunk treemap must stack all other cells in 1 column below vjs").toBe(true);
  await page.evaluate(() => window.scrollTo(0, 0));
  await expect(page.getByTestId("browser-treemap")).toHaveAttribute("data-compact", "false");

  // 2. Verify standalone /inkwork/ studio still exposes strictly turboprop and maglev as top-level machines and Ortho callouts do not overlap
  await page.goto("/inkwork/index.html#turboprop");
  const topMachines = await page.evaluate(() =>
    window.gewu.assemblies().filter((a) => !a.parent).map((a) => a.id)
  );
  expect(topMachines).toEqual(["turboprop", "maglev"]);

  await page.goto("/inkwork/index.html?embed=1&preset=drawing#maglev");
  await expect(page.locator(".balloon")).toHaveCount(0);
  await expect(page.locator(".sheet-callout")).toHaveCount(6);
  await expect(page.getByTestId("ortho-title-block")).toBeVisible();
  const calloutOverlap = await page.locator(".sheet-callout rect").evaluateAll((rects) => {
    const boxes = rects.map((r) => r.getBoundingClientRect());
    for (let i = 0; i < boxes.length; i += 1) {
      for (let j = i + 1; j < boxes.length; j += 1) {
        const a = boxes[i];
        const b = boxes[j];
        const hit = !(a.right <= b.left + 1 || b.right <= a.left + 1 || a.bottom <= b.top + 1 || b.bottom <= a.top + 1);
        if (hit) return { i, j, a, b };
      }
    }
    return null;
  });
  expect(calloutOverlap, "Maglev Ortho callouts must never overlap").toBeNull();
});

test("navbar, hero pitch, section headers, and footer theme toggle match streamlined layout", async ({
  page,
}) => {
  await page.goto("/");
  await expect(page.getByTestId("verus-code-workbench")).toHaveCount(0);
  const ids = await page.locator("main > section").evaluateAll((ss) => ss.map((s) => s.id));
  expect(ids).toEqual(["ratchet", "scope", "coverage"]);

  // Simple-function proof intro sits directly before BrowserPipeline/BrowserAnatomyTreemap, uses plain English titles, and renders color-coded Verus code inside all 3 step cards
  const proofIntro = page.getByTestId("proof-intro");
  await expect(proofIntro.locator("h2.ch-section-title")).toHaveText("How a Proof Is Built on One Function");
  await expect(page.getByTestId("proof-intro-step-spec")).toContainText("Define the right answer in plain math");
  await expect(page.getByTestId("proof-intro-step-contract")).toContainText("Add input and output rules to the Rust function");
  await expect(page.getByTestId("proof-intro-step-solver")).toContainText("Ask Z3 to find any input that gives the wrong answer");
  await expect(proofIntro).not.toContainText("Attach requires & ensures");
  await expect(proofIntro).not.toContainText("negates ensures");
  await expect(page.getByTestId("step-snippet-spec")).toContainText("pub open spec fn upper_hex_digit");
  await expect(page.getByTestId("step-snippet-contract")).toContainText("requires n < 16");
  await expect(page.getByTestId("step-snippet-solver")).toContainText("solve(r != upper_hex_digit(n))");
  const specTokenCount = await proofIntro.locator(".ch-tok-spec").count();
  expect(specTokenCount, "step cards must render stylized color-coded Verus tokens").toBeGreaterThan(4);
  await expect(page.getByTestId("intro-z3-verdict")).toHaveAttribute("data-tone", "proved");
  await expect(page.getByTestId("intro-vc-formula")).toContainText("UNSAT");

  await page.getByTestId("proof-intro-step-spec").click();
  await expect(page.getByTestId("proof-intro-step-spec")).toHaveAttribute("aria-selected", "true");
  await page.getByTestId("proof-intro-step-contract").click();
  await expect(page.getByTestId("proof-intro-step-contract")).toHaveAttribute("aria-selected", "true");

  await page.getByTestId("intro-mode-bug").click();
  await expect(page.getByTestId("intro-z3-verdict")).toHaveAttribute("data-tone", "fail");
  await expect(page.getByTestId("intro-file-label")).toHaveText("illustrative bug — not in vurl");
  await expect(page.getByTestId("intro-vc-formula")).toContainText("n = 10");
  await page.getByTestId("intro-mode-verified").click();
  await expect(page.getByTestId("intro-z3-verdict")).toHaveAttribute("data-tone", "proved");
  await expect(page.getByTestId("intro-file-label")).toHaveText("browser/url/src/percent.rs");

  // Navbar dropped Architecture, Scope, CVEs; GitHub is an icon; theme switcher moved to footer
  const navTargets = await page.locator(".ch-nav a").evaluateAll((as) => as.map((a) => a.getAttribute("href")));
  expect(navTargets).toEqual(["#ratchet"]);
  await expect(page.locator(".ch-topbar [data-testid='theme-switch']")).toHaveCount(0);
  await expect(page.locator(".ch-footer [data-testid='theme-switch']")).toBeVisible();
  const githubLink = page.getByTestId("nav-github");
  await expect(githubLink.locator("svg")).toBeVisible();
  await expect(githubLink).toHaveText("");

  // Machined aircraft-aluminum nav panels span the full vertical height of the topbar with flush screw styling
  const aluCheck = await page.getByTestId("machined-topbar").evaluate((bar) => {
    const barRect = bar.getBoundingClientRect();
    const btns = Array.from(bar.querySelectorAll(".ch-alu-btn"));
    return {
      barHeight: Math.round(barRect.height),
      count: btns.length,
      allFullHeight: btns.every((b) => Math.abs(b.getBoundingClientRect().height - barRect.height) <= 2),
      allScrewed: btns.every((b) => getComputedStyle(b).backgroundImage.includes("data:image/svg+xml")),
      allDivided: btns.every((b) => parseFloat(getComputedStyle(b).borderLeftWidth) >= 1),
    };
  });
  expect(aluCheck.count).toBe(4);
  expect(aluCheck.allFullHeight, "machined nav buttons must split the full vertical height of the bar").toBe(true);
  expect(aluCheck.allScrewed, "machined nav buttons must render flush screw/rivet details").toBe(true);
  expect(aluCheck.allDivided, "machined nav buttons must have vertical panel seam dividers").toBe(true);

  // Stylized CØNDUIT stencil SVG logotype sits small in the top-left machined brand plate (not in the hero), and hero is restored
  const lede = page.getByTestId("lede");
  await expect(lede.locator("svg[data-testid='brand-conduit-wordmark']")).toHaveCount(0);
  await expect(lede.locator("svg[data-testid='hero-conduit-wordmark']")).toHaveCount(0);
  const wordmark = page.getByTestId("machined-topbar").getByTestId("brand-conduit-wordmark");
  await expect(wordmark).toBeVisible();
  const wordmarkCheck = await wordmark.evaluate((svg) => {
    const svgRect = svg.getBoundingClientRect();
    const barRect = svg.closest('[data-testid="machined-topbar"]').getBoundingClientRect();
    const firstGroupFill = svg.querySelector("g")?.getAttribute("fill") || "";
    return {
      pathCount: svg.querySelectorAll("path").length,
      inTopLeft: svgRect.left < 60 && svgRect.top >= barRect.top && svgRect.bottom <= barRect.bottom,
      compactSize: svgRect.height >= 11 && svgRect.height <= 16 && svgRect.width < 130,
      hasGradientFill: firstGroupFill.startsWith("url(#ch-wordmark-grad-"),
      filter: getComputedStyle(svg).filter || "",
    };
  });
  expect(wordmarkCheck.pathCount).toBe(14);
  expect(wordmarkCheck.inTopLeft, "CØNDUIT wordmark must sit inside the top-left machined brand plate").toBe(true);
  expect(wordmarkCheck.compactSize, "CØNDUIT top-left wordmark must stay compact (~13px tall)").toBe(true);
  expect(wordmarkCheck.hasGradientFill).toBe(true);
  expect(wordmarkCheck.filter).toContain("drop-shadow");

  // Clear first-principles hero pitch, Goldman industrial display font & section headers
  await expect(lede.locator("h1")).toHaveText("A formally verified browser engine.");
  const h1Font = await lede.locator("h1").evaluate((el) => getComputedStyle(el).fontFamily);
  expect(h1Font).toContain("Goldman");
  await expect(lede).toContainText("workbench for learning what formal verification can do");
  await expect(lede).not.toContainText("Don’t test");
  await expect(page.getByTestId("cta-workbench")).toHaveAttribute("href", "workbench.html");

  await expect(page.locator("#ratchet h2.ch-section-title")).toHaveText("Browser Engine Components");
  await expect(page.getByTestId("honesty-card").locator("h3")).toHaveText(
    "Evolving Verification Process Components"
  );

  const body = await page.locator("body").innerText();
  for (const stale of [
    "vjs is 0% built",
    "Only vurl is implemented",
    "Bytecode + simulation proof deferred to J7",
    "Honesty clause",
    "Apple Silicon",
    "One proved kernel in front of disposable renderers",
    "What verifies today",
    "Unbuilt boundary",
  ]) {
    expect(body, `stale phrase must not appear: ${stale}`).not.toContain(stale);
  }
});

test("dedicated workbench.html: 4-state Verus workbench, fix-typo action, and live 11-crate proof explorer", async ({
  page,
}) => {
  await page.goto("/");
  await page.getByTestId("cta-workbench").click();
  await expect(page).toHaveURL(/workbench\.html$/);
  await expect(page.locator("#proofs h2.ch-section-title")).toHaveText(
    "How Verus proves every possible input"
  );
  await expect(page.getByTestId("how-verus-steps")).toContainText("Symbolic variables");
  await expect(page.getByTestId("how-verus-steps")).toContainText("Search for any input that breaks the rule");
  await expect(page.getByTestId("how-verus-steps")).toContainText("Loop induction");
  await expect(page.locator("body")).not.toContainText("Tests check examples.");
  await expect(page.getByTestId("verus-file")).toHaveText("browser/url/src/percent.rs");
  await expect(page.getByTestId("inlay-state-8")).toHaveText("verified");
  await expect(page.getByTestId("z3-vc-formula")).toContainText("assert(r != spec_upper_hex_digit(n))");

  const overflow = await page
    .getByTestId("verus-code-workbench")
    .evaluate((el) => el.scrollWidth - el.clientWidth);
  expect(overflow, "Verus code workbench must not overflow horizontally").toBeLessThanOrEqual(2);

  // Switch to Counterexample -> verify Z3 model -> click Fix Typo button back to Verified
  await page.getByTestId("state-failed").click();
  await expect(page.getByTestId("inlay-state-4")).toHaveText("failed");
  await expect(page.getByTestId("z3-counterexample")).toContainText('0x46 ("F")');
  await page.getByTestId("btn-fix-typo").click();
  await expect(page.getByTestId("verus-file")).toHaveText("browser/url/src/percent.rs");
  await expect(page.getByTestId("inlay-state-8")).toHaveText("verified");

  // Switch to Timeout & Admit states
  await page.getByTestId("state-timeout").click();
  await expect(page.getByTestId("inlay-state-4")).toHaveText("timeout");
  await page.getByTestId("state-admit").click();
  await expect(page.getByTestId("inlay-state-5")).toHaveText("admit");

  // Live 11-crate proof source explorer fetches real .rs files
  await page.getByTestId("tab-live-proofs").click();
  await expect(page.getByTestId("live-proof-file")).toHaveText("browser/url/src/ipv6.rs");
  await expect(page.getByTestId("live-proof-source")).toContainText("spec_hex_run");

  await page.getByTestId("proof-crate-vjs_vm").click();
  await expect(page.getByTestId("live-proof-file")).toHaveText("browser/vjs-vm/src/compiler_proof.rs");
  await expect(page.getByTestId("live-proof-source")).toContainText("CompCert");

  await page.getByTestId("proof-crate-vwebauthn").click();
  await expect(page.getByTestId("live-proof-file")).toHaveText("browser/vwebauthn/src/ceremony.rs");
  await expect(page.getByTestId("live-proof-source")).toContainText("theorem_backup_state_requires_eligibility");

  // Direct ?crate= deep-link opens workbench directly on that crate's live Verus proof
  await page.goto("/workbench.html?crate=vjs_object");
  await expect(page.getByTestId("live-proof-file")).toHaveText("browser/vjs-object/src/invariants_proof.rs");
  await expect(page.getByTestId("live-proof-source")).toContainText("Prototype");
});

test("footer theme switch toggles dark/light mode cleanly, syncs Inkwork hero backdrop, and persists", async ({ page }) => {
  await page.goto("/");
  const bgFrame = page.getByTestId("hero-turboprop-bg").frameLocator("iframe.ch-hero-backdrop-frame");
  await expect(page.locator("html")).toHaveAttribute("data-theme", "dark");
  await expect(bgFrame.locator("html")).toHaveAttribute("data-theme", "obsidian");
  await page.locator(".ch-footer").getByTestId("theme-switch").click();
  await expect(page.locator("html")).toHaveAttribute("data-theme", "light");
  await expect(bgFrame.locator("html")).toHaveAttribute("data-theme", "paper");
  await page.reload();
  await expect(page.locator("html")).toHaveAttribute("data-theme", "light");
  await expect(bgFrame.locator("html")).toHaveAttribute("data-theme", "paper");
});

test("section 3 (#ratchet): 11-crate ledger, scope boundary, and collapsible engineering drawers", async ({
  page,
}) => {
  await page.goto("/");
  const cratesTable = page.getByTestId("crates-table");
  await expect(cratesTable.locator("tbody tr")).toHaveCount(ratchet.crates.length);
  for (const c of ratchet.crates) {
    await expect(cratesTable).toContainText(c.name);
    const codeLink = page.getByTestId(`crate-code-${c.name}`).locator("a");
    await expect(codeLink).toHaveAttribute(
      "href",
      `https://github.com/maceip/conduit-lab/tree/main/${c.path}`
    );
  }

  // Disclosure card stays accurate and never truncates
  const card = page.getByTestId("honesty-card");
  await expect(card).toContainText("WebAssembly 1.0");
  await expect(card).toContainText("non-interference theorems");
  const clipped = await card.evaluate((el) => el.scrollWidth - el.clientWidth);
  expect(clipped, "scope disclosure card must not truncate").toBeLessThanOrEqual(2);

  // Secondary engineering deep-dives are collapsed by default to keep the page uncluttered
  const benchDrawer = page.getByTestId("bench-drawer");
  const dagDrawer = page.getByTestId("dag-drawer");
  const tradeoffsDrawer = page.getByTestId("tradeoffs-drawer");
  await expect(benchDrawer).not.toHaveAttribute("open", "");
  await expect(dagDrawer).not.toHaveAttribute("open", "");
  await expect(tradeoffsDrawer).not.toHaveAttribute("open", "");

  // Expand benchmarks & conformance drawer
  await benchDrawer.locator("summary").click();
  await expect(benchDrawer).toHaveAttribute("open", "");
  const benchCard = page.getByTestId("vm-benchmarks");
  await expect(benchCard).toContainText(`${ratchet.vm_benchmarks_geomean_speedup}×`);
  const benchOverflow = await benchCard
    .locator(".ch-table-card")
    .evaluate((el) => el.scrollWidth - el.clientWidth);
  expect(benchOverflow, "VM benchmark table must fit without horizontal clipping").toBeLessThanOrEqual(2);

  const suites = page.getByTestId("suites-table");
  await expect(suites.locator("tbody tr")).toHaveCount(ratchet.test262_suites.length);
  await expect(suites).toContainText(totalDiffCases.toLocaleString("en-US"));
  await expect(page.getByTestId("fuel-theorem")).toContainText("Unsupported(f)");

  // Expand obligation DAG drawer and verify zero node overlap + interactive node inspection
  await dagDrawer.locator("summary").click();
  await expect(dagDrawer).toHaveAttribute("open", "");
  await expect(page.getByTestId("dag-summary")).toContainText("13 obligations");

  const dagOverlap = await page.locator(".ch-dag-node").evaluateAll((nodes) => {
    const rects = nodes.map((n) => n.getBoundingClientRect());
    for (let i = 0; i < rects.length; i++) {
      for (let j = i + 1; j < rects.length; j++) {
        const a = rects[i];
        const b = rects[j];
        const overlaps = !(a.right <= b.left || b.right <= a.left || a.bottom <= b.top || b.bottom <= a.top);
        if (overlaps) return { i, j, a, b };
      }
    }
    return null;
  });
  expect(dagOverlap, "Proof DAG nodes must never overlap").toBeNull();

  await page.getByTestId("dag-node-ipv4_parse").click();
  await expect(page.getByTestId("dag-inspector")).toContainText("ipv4_parse");
  await expect(page.getByTestId("dag-inspector")).toContainText("ipv4_number");

  // Expand tradeoffs drawer and verify all 9 architectural decisions render cleanly
  await tradeoffsDrawer.locator("summary").click();
  await expect(tradeoffsDrawer).toHaveAttribute("open", "");
  const tradeoffs = page.getByTestId("tradeoffs");
  await expect(tradeoffs.locator("tbody tr")).toHaveCount(9);
  await expect(tradeoffs).toContainText("What we give up");
});

test("section 4 (#scope): live scale bars and prior-art table fit cleanly", async ({ page }) => {
  await page.goto("/");
  await expect(page.getByTestId("scale-sel4")).toHaveText("8,700 LOC");
  await expect(page.getByTestId("scale-conduit")).toHaveText(`${totals.source_lines.toLocaleString("en-US")} LOC`);

  const table = page.getByTestId("systems-table");
  await expect(table.locator("tbody tr")).toHaveCount(9);
  const wrapOverflow = await table.locator("..").evaluate((el) => el.scrollWidth - el.clientWidth);
  expect(wrapOverflow, "prior-art table must fit its column").toBeLessThanOrEqual(2);
});

test("section 5 (#coverage): 20-CVE appendix is collapsed at bottom by default and interactive on expand", async ({
  page,
}) => {
  await page.goto("/");
  const cveDrawer = page.getByTestId("cve-drawer");
  await expect(cveDrawer).not.toHaveAttribute("open", "");
  await expect(page.getByTestId("cve-table")).not.toBeVisible();

  // Expand CVE appendix drawer
  await cveDrawer.locator("summary").click();
  await expect(cveDrawer).toHaveAttribute("open", "");
  await expect(page.getByTestId("packet-count")).toHaveText("20 CVEs");
  await expect(page.locator("#coverage")).toContainText("13/20");
  await expect(page.locator("#coverage")).toContainText("3/20");
  await expect(page.locator("#coverage")).toContainText("4/20");

  // Default selected CVE is first row
  const detail = page.getByTestId("cve-detail");
  await expect(detail).toContainText("CVE-2026-125350");
  await expect(detail).toContainText("157.0.8103.50");

  // Filter to graphics gap (4 CVEs) and inspect Skia CVE
  await page.getByTestId("cve-filter-graphics").click();
  await expect(page.getByTestId("packet-count")).toHaveText("4 CVEs");
  await expect(page.getByTestId("cve-table").locator("tbody tr")).toHaveCount(4);
  await page.getByTestId("cve-row-CVE-2026-3909").click();
  await expect(detail).toContainText("CVE-2026-3909");
  await expect(detail).toContainText("Outside formal verification");

  // Filter back to all
  await page.getByTestId("cve-filter-all").click();
  await expect(page.getByTestId("cve-table").locator("tbody tr")).toHaveCount(20);
});

test("workbench.html navbar uses GitHub icon and places theme toggle in footer", async ({ page }) => {
  await page.goto("/workbench.html");
  await expect(page.getByTestId("workbench-back").getByTestId("brand-conduit-wordmark")).toBeVisible();
  await expect(page.locator(".ch-topbar [data-testid='theme-switch']")).toHaveCount(0);
  await expect(page.locator(".ch-footer [data-testid='theme-switch']")).toBeVisible();
  const githubLink = page.getByTestId("nav-github");
  await expect(githubLink.locator("svg")).toBeVisible();
  await expect(githubLink).toHaveText("");

  // Machined aircraft-aluminum nav panels span the full vertical height of the topbar with flush screw styling
  const aluCheck = await page.getByTestId("machined-topbar").evaluate((bar) => {
    const barRect = bar.getBoundingClientRect();
    const btns = Array.from(bar.querySelectorAll(".ch-alu-btn"));
    return {
      barHeight: Math.round(barRect.height),
      count: btns.length,
      allFullHeight: btns.every((b) => Math.abs(b.getBoundingClientRect().height - barRect.height) <= 2),
      allScrewed: btns.every((b) => getComputedStyle(b).backgroundImage.includes("data:image/svg+xml")),
      allDivided: btns.every((b) => parseFloat(getComputedStyle(b).borderLeftWidth) >= 1),
    };
  });
  expect(aluCheck.count).toBe(3);
  expect(aluCheck.allFullHeight, "machined nav buttons must split the full vertical height of the bar").toBe(true);
  expect(aluCheck.allScrewed, "machined nav buttons must render flush screw/rivet details").toBe(true);
  expect(aluCheck.allDivided, "machined nav buttons must have vertical panel seam dividers").toBe(true);
});

test("provenance footer and staged local assets resolve with HTTP 200", async ({ page, request }) => {
  await page.goto("/");
  const footer = page.getByTestId("provenance-footer");
  await expect(footer).toContainText("browser/ratchet.json");
  await expect(footer).toContainText("data/stats.json");
  for (const h of [
    "browser/ratchet.json",
    "data/stats.json",
    "workbench.html",
    "inkwork/index.html",
    "inkwork/fonts/cormorant-500.woff2",
    "assets/fonts/ibm-plex-sans-latin.woff2",
    "assets/fonts/goldman-700-latin.woff2",
    "assets/fonts/goldman-400-latin.woff2",
    "irrigation.html",
    "v8-anatomy.html",
    "v8-iso/pages/fig-01-isolate.html",
    "v8-iso/pages/fig-02-pointer-tagging.html",
    "v8-iso/pages/fig-03-hidden-classes.html",
    "v8-iso/pages/fig-04-parser.html",
    "v8-iso/pages/fig-05-ignition.html",
    "v8-iso/pages/fig-06-torque-csa.html",
    "v8-iso/pages/fig-07-old-space.html",
    "v8-iso/pages/fig-08-new-space.html",
    "v8-iso/pages/showcase-01-jet-engine.html",
    "v8-iso/pages/showcase-02-sports-car.html",
    "v8-iso/pages/showcase-03-cruise-ship.html",
    "styles.css",
    "assets/conduit-favicon.png",
    "assets/conduit-mark.png",
    "assets/hero-modules-backdrop.webp",
    "assets/hw-kernel.webp",
    "assets/hw-prover.webp",
    "assets/hw-synthesis.webp",
    "assets/hw-waveform.webp",
    "assets/sticker-shield.webp",
    "assets/sticker-scroll.webp",
    "assets/sticker-knot.webp",
    "assets/sticker-lock.webp",
    "assets/conduit-arch-iso.webp",
    "assets/conduit-banner-wide.jpg",
    "assets/fonts/archivo-latin.woff2",
    "assets/fonts/manrope-latin.woff2",
    "assets/fonts/jetbrains-mono-latin.woff2",
    "data/examples/browser-vjs_vm-compiler_proof.rs",
    "data/logs/browser-vjs_vm.log",
    "data/examples/browser-vwebauthn-ceremony.rs",
    "data/logs/browser-vwebauthn.log",
  ]) {
    expect((await request.get(`/${h}`)).status(), h).toBe(200);
  }
});

test("missing ratchet.json and stats.json show load-error and not recorded", async ({ page }) => {
  await page.route("**/browser/ratchet.json", (r) => r.fulfill({ status: 404, body: "" }));
  await page.route("**/data/stats.json", (r) => r.fulfill({ status: 404, body: "" }));
  await page.goto("/");
  await expect(page.getByTestId("load-error")).toBeVisible();
  await expect(page.getByTestId("load-error")).toContainText("HTTP 404");
  await expect(page.getByTestId("intro-vc-formula")).toContainText("not recorded");
  await expect(page.getByTestId("stat-verified queries")).toHaveText("not recorded");
  await expect(page.getByTestId("stat-trusted items")).toHaveText("not recorded");
  await expect(page.getByTestId("stat-re-verify time")).toHaveText("not recorded");
  await expect(page.getByTestId("stat-differential cases")).toHaveText("not recorded");
  await expect(page.getByTestId("scale-conduit")).toHaveText("not recorded");
  await expect(page.getByTestId("crates-table-missing")).toContainText("not recorded");
  await expect(page.getByTestId("treemap-cell-vjs")).toContainText("not recorded");
  await expect(page.getByTestId("arch-inspector")).toContainText("not recorded");
});

test("hero synchronized browser flowchart and browser wireframe treemap mirror components and live telemetry", async ({
  page,
}) => {
  await page.goto("/");
  const flowchart = page.getByTestId("browser-flowchart");
  const treemap = page.getByTestId("browser-treemap");
  const inspector = page.getByTestId("arch-inspector");
  await expect(flowchart).toBeVisible();
  await expect(treemap).toBeVisible();

  const expectedIds = ["net", "vurl", "webauthn", "kernel", "html_css", "vjs", "webidl", "vwasm", "dawn", "sandbox"];
  for (const id of expectedIds) {
    await expect(page.getByTestId(`flowchart-node-${id}`)).toBeVisible();
    await expect(page.getByTestId(`treemap-cell-${id}`)).toBeVisible();
  }

  // Color-coordinated ownership classes match verified vs in-progress vs delegated
  await expect(page.getByTestId("flowchart-node-vjs")).toHaveAttribute("data-tone", "proved");
  await expect(page.getByTestId("treemap-cell-vjs")).toHaveAttribute("data-tone", "proved");
  await expect(page.getByTestId("flowchart-node-webauthn")).toHaveAttribute("data-tone", "proved");
  await expect(page.getByTestId("treemap-cell-webauthn")).toHaveAttribute("data-tone", "proved");
  await expect(page.getByTestId("flowchart-node-kernel")).toHaveAttribute("data-tone", "implementing");
  await expect(page.getByTestId("treemap-cell-kernel")).toHaveAttribute("data-tone", "implementing");
  await expect(page.getByTestId("flowchart-node-dawn")).toHaveAttribute("data-tone", "delegated");
  await expect(page.getByTestId("treemap-cell-dawn")).toHaveAttribute("data-tone", "delegated");

  // Default selection is vjs with live computed sum across its 8 crates
  const vjsCrates = ratchet.crates.filter((c) => c.name.startsWith("vjs") && c.name !== "vjs_webidl");
  const vjsQueries = vjsCrates.reduce((acc, c) => acc + c.verified, 0);
  await expect(page.getByTestId("treemap-cell-vjs")).toContainText(`${vjsQueries.toLocaleString("en-US")} q`);
  await expect(inspector).toContainText(`${vjsQueries.toLocaleString("en-US")} proof queries`);

  // Click dawn in left flowchart -> synchronizes active state to right browser wireframe treemap
  await page.getByTestId("flowchart-node-dawn").click();
  await expect(page.getByTestId("flowchart-node-dawn")).toHaveAttribute("aria-pressed", "true");
  await expect(page.getByTestId("treemap-cell-dawn")).toHaveAttribute("aria-pressed", "true");
  await expect(page.getByTestId("treemap-cell-dawn")).toHaveAttribute("data-active", "true");
  await expect(inspector).toContainText("Not implementing directly");

  // Click vurl in right treemap -> synchronizes active state back to left flowchart & opens live vurl Verus proof right beneath the vurl row of crates-table
  const vurlCrate = ratchet.crates.find((c) => c.name === "vurl");
  await page.getByTestId("treemap-cell-vurl").click();
  await expect(page.getByTestId("flowchart-node-vurl")).toHaveAttribute("aria-pressed", "true");
  await expect(page.getByTestId("flowchart-node-vurl")).toHaveAttribute("data-active", "true");
  await expect(inspector).toContainText(`${vurlCrate.verified.toLocaleString("en-US")} proof queries`);
  await expect(page.getByTestId("crate-proof-row")).toBeVisible();
  await expect(page.getByTestId("inline-proof-file")).toHaveText("browser/url/src/ipv6.rs");
  await expect(page.getByTestId("inline-proof-source")).toContainText("lemma_set_view");

  // Click webauthn in right treemap -> synchronizes flowchart & opens live vwebauthn ceremony proof
  const webauthnCrate = ratchet.crates.find((c) => c.name === "vwebauthn");
  await page.getByTestId("treemap-cell-webauthn").click();
  await expect(page.getByTestId("flowchart-node-webauthn")).toHaveAttribute("aria-pressed", "true");
  await expect(page.getByTestId("flowchart-node-webauthn")).toHaveAttribute("data-active", "true");
  await expect(inspector).toContainText(`${webauthnCrate.verified.toLocaleString("en-US")} proof queries`);
  await expect(page.getByTestId("inline-proof-file")).toHaveText("browser/vwebauthn/src/ceremony.rs");
  await expect(page.getByTestId("inline-proof-source")).toContainText("theorem_backup_state_requires_eligibility");

  // Clicking a row directly in crates-table switches the inline Verus proof to that row's proof and supports full-file toggle
  await page.getByTestId("crate-row-vjs_object").click();
  await expect(page.getByTestId("inline-proof-file")).toHaveText("browser/vjs-object/src/invariants_proof.rs");
  await expect(page.getByTestId("inline-proof-source")).toContainText("theorem_prototype_chain_acyclic");
  await expect(page.getByTestId("inline-proof-open-workbench")).toHaveAttribute(
    "href",
    "workbench.html?crate=vjs_object"
  );
  await page.getByTestId("inline-proof-toggle-full").click();
  await expect(page.getByTestId("inline-proof-toggle-full")).toHaveText("Show proof excerpt");
  await page.getByTestId("inline-proof-toggle-full").click();

  // Hovering individual items in BrowserAnatomyTreemap must NEVER scroll the page or shift layout heights
  for (const vw of [1280, 850]) {
    await page.setViewportSize({ width: vw, height: 860 });
    const scrollTargets = await page.evaluate(() => {
      const pipeTop =
        window.scrollY +
        document.querySelector('[data-testid="pipeline-slot"]').getBoundingClientRect().top -
        68;
      const cratesTop =
        window.scrollY +
        document.querySelector('[data-testid="crates-table"]').getBoundingClientRect().top -
        80;
      return [Math.max(0, Math.round(pipeTop)), Math.round(cratesTop), Math.round(cratesTop + 320)];
    });
    for (const scrollTarget of scrollTargets) {
      await page.evaluate(
        (y) =>
          new Promise((resolve) => {
            window.scrollTo({ top: y, behavior: "instant" });
            setTimeout(resolve, 250);
          }),
        scrollTarget
      );
      const baseline = await page.evaluate(() => ({
        scrollY: Math.round(window.scrollY),
        docH: document.documentElement.scrollHeight,
        heroH: document.querySelector('[data-testid="lede"]').getBoundingClientRect().height,
        tmapH: document.querySelector('[data-testid="browser-treemap"]').getBoundingClientRect().height,
      }));
      for (const id of expectedIds) {
        const box = await page.getByTestId(`treemap-cell-${id}`).boundingBox();
        expect(box, `treemap-cell-${id} must be in viewport`).not.toBeNull();
        await page.mouse.move(box.x + box.width / 2, box.y + box.height / 2);
        const after = await page.evaluate(() => ({
          scrollY: Math.round(window.scrollY),
          docH: document.documentElement.scrollHeight,
          heroH: document.querySelector('[data-testid="lede"]').getBoundingClientRect().height,
          tmapH: document.querySelector('[data-testid="browser-treemap"]').getBoundingClientRect().height,
        }));
        expect(
          after.scrollY,
          `hovering treemap-cell-${id} at vw=${vw}, scrollY=${scrollTarget} must not scroll page`
        ).toBe(baseline.scrollY);
        expect(after.docH, `document scrollHeight must not change on ${id} hover at vw=${vw}`).toBe(baseline.docH);
        expect(
          Math.abs(after.heroH - baseline.heroH),
          `hero height must stay constant on ${id} hover at vw=${vw}`
        ).toBeLessThanOrEqual(0.5);
        expect(
          Math.abs(after.tmapH - baseline.tmapH),
          `treemap height must stay constant on ${id} hover at vw=${vw}`
        ).toBeLessThanOrEqual(0.5);
      }
    }
  }
  await page.mouse.move(10, 10);
  await page.setViewportSize({ width: 1280, height: 860 });
  await page.evaluate(() => window.scrollTo({ top: 0, behavior: "instant" }));

  // Verify zero horizontal overflow and unclipped crates-table + Evolving Verification Process Components across desktop, split-pane, and mobile
  for (const vw of [1440, 1280, 1050, 850]) {
    await page.setViewportSize({ width: vw, height: 860 });
    const pageOverflow = await page.evaluate(() => document.documentElement.scrollWidth - window.innerWidth);
    expect(pageOverflow, `page must not overflow horizontally at ${vw}px`).toBeLessThanOrEqual(1);

    const tableOverflow = await page
      .getByTestId("crates-table")
      .locator("..")
      .evaluate((el) => el.scrollWidth - el.clientWidth);
    expect(tableOverflow, `crates-table must not clip horizontally at ${vw}px`).toBeLessThanOrEqual(2);

    const visibleHeaders = await page
      .getByTestId("crates-table")
      .locator("thead th")
      .evaluateAll((ths) => ths.filter((th) => getComputedStyle(th).display !== "none").length);
    expect(visibleHeaders, `all 8 crates-table columns must render at ${vw}px`).toBe(8);

    const honestyOverflow = await page
      .getByTestId("honesty-card")
      .evaluate((el) => el.scrollWidth - el.clientWidth);
    expect(honestyOverflow, `honesty-card must not clip at ${vw}px`).toBeLessThanOrEqual(2);
  }

  // Mobile (390x844): inline 1-column treemap below hero, zero page overflow, touch-synchronized selection
  await page.setViewportSize({ width: 390, height: 844 });
  await expect(page.getByTestId("browser-treemap")).toHaveAttribute("data-compact", "true");
  const mobileState = await page.evaluate(() => {
    const rail = document.querySelector('[data-testid="sticky-treemap-rail"]');
    const tmap = document.querySelector('[data-testid="browser-treemap"]');
    const flow = document.querySelector('[data-testid="browser-flowchart"]').getBoundingClientRect();
    const tmapRect = tmap.getBoundingClientRect();
    return {
      overflow: document.documentElement.scrollWidth - window.innerWidth,
      railPosition: getComputedStyle(rail).position,
      compact: tmap.getAttribute("data-compact"),
      belowFlowchart: tmapRect.top >= flow.bottom - 1,
    };
  });
  expect(mobileState.overflow, "page must not overflow horizontally at 390px").toBeLessThanOrEqual(1);
  expect(mobileState.railPosition).toBe("static");
  expect(mobileState.compact).toBe("true");
  expect(mobileState.belowFlowchart).toBe(true);
  await page.getByTestId("treemap-cell-vwasm").click();
  await expect(page.getByTestId("flowchart-node-vwasm")).toHaveAttribute("aria-pressed", "true");
  await page.setViewportSize({ width: 1280, height: 860 });
});

// Each of these alone must turn the crate's dot, its count, the workspace total and (for vurl) the DAG red.
for (const [why, mutate] of [
  ["Verus exits non-zero", (c) => (c.verify_exit = 1)],
  ["Verus reports errors", (c) => (c.errors = 1)],
  ["not verified under --no-cheating", (c) => (c.no_cheating = false)],
  ["report predates the no_cheating field", (c) => delete c.no_cheating],
  ["a trust marker is present", (c) => (c.trusted.axiom = 1)],
  ["a vacuous contract is present", (c) => (c.vacuous_requires = 1)],
  ["cargo test exits non-zero", (c) => (c.tests_exit = 101)],
  ["a test failed", (c) => (c.tests_failed = 1)],
]) {
  test(`vurl is not shown as verified when ${why}`, async ({ page }) => {
    const row = page.getByTestId("crates-table").locator("tbody tr").first();
    const total = page.getByTestId("crates-table").locator("tfoot tr");
    await page.goto("/");
    await expect(row.locator(".ch-status-dot")).toHaveAttribute("data-tone", "proved");
    await expect(total).toContainText("All crates verified");
    const dagBefore = await page.locator(".ch-dag-node").evaluateAll((ns) => ns.map((n) => n.outerHTML));

    const changed = JSON.parse(JSON.stringify(ratchet));
    mutate(changed.crates[0]);
    await page.route("**/browser/ratchet.json", (r) => r.fulfill({ json: changed }));
    await page.reload();
    await expect(row).toContainText("vurl");
    await expect(row.locator(".ch-status-dot")).toHaveAttribute("data-tone", "fail");
    await expect(page.getByTestId("flowchart-node-vurl")).toHaveAttribute("data-tone", "fail");
    await expect(page.getByTestId("treemap-cell-vurl")).toHaveAttribute("data-tone", "fail");
    await expect(total).toContainText("Some crates fail a proof, trust, or test check");
    const dagAfter = await page.locator(".ch-dag-node").evaluateAll((ns) => ns.map((n) => n.outerHTML));
    expect(dagAfter, "DAG must stop showing its nodes as verified").not.toEqual(dagBefore);
  });
}
