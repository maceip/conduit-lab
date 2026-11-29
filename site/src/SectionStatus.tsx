import React, { useEffect, useState } from 'react';
import {
  NR,
  allCratesOk,
  blobUrl,
  crateOk,
  loadText,
  ratchetTotals,
  sumDifferentialCases,
  sumTrusted,
  treeUrl,
  trustedTotal,
  type Ratchet,
} from './data';
import { TRADEOFFS } from './content/tradeoffs';
import { FUEL_THEOREM } from './content/vjs';
import { VURL_DAG_EDGES, VURL_DAG_NODES } from './content/vurl';
import { BROWSER_SUBSYSTEMS, type SubsystemSelection } from './HeroArchitecture';
import { IconArrowRight, IconChevron, IconExternal } from './icons';
import { ProofDag, Source } from './parts';

const CRATE_TO_SUBSYSTEM = new Map<string, string>(
  BROWSER_SUBSYSTEMS.flatMap((s) => s.crates.map((crateName) => [crateName, s.id] as const)),
);

const VERUS_CLAUSE_RE =
  /^\s*(pub\s+)?(open\s+|closed\s+)?(proof\s+fn|spec\s+fn)\b|^\s*(requires|ensures|decreases|invariant|assert)\b/;

function extractProofWindow(text: string, fullFile: boolean): { startLine: number; lines: string[]; totalLines: number } {
  const all = text.split('\n');
  if (fullFile) {
    return { startLine: 1, lines: all, totalLines: all.length };
  }
  let idx = all.findIndex((l) => /^\s*(pub\s+)?proof\s+fn\b/.test(l));
  if (idx < 0) idx = all.findIndex((l) => /^\s*pub\s+(open\s+)?spec\s+fn\b/.test(l));
  if (idx < 0) idx = 0;
  let start = idx;
  while (start > 0 && /^\s*(\/\/\/|#\[)/.test(all[start - 1])) {
    start -= 1;
  }
  return {
    startLine: start + 1,
    lines: all.slice(start, start + 48),
    totalLines: all.length,
  };
}

const SectionStatus: React.FC<{
  ratchet: Ratchet | null;
  selection?: SubsystemSelection;
}> = ({ ratchet, selection }) => {
  const [localExpanded, setLocalExpanded] = useState<string | null>(null);
  const [fullFileMode, setFullFileMode] = useState<boolean>(false);
  const [proofCache, setProofCache] = useState<Record<string, string>>({});
  const [proofError, setProofError] = useState<string | null>(null);
  const [loadingProof, setLoadingProof] = useState<boolean>(false);

  const expandedCrate = selection ? selection.expandedCrate : localExpanded;
  const toggleCrateProof = (crateName: string) => {
    const next = expandedCrate === crateName ? null : crateName;
    setFullFileMode(false);
    if (selection) {
      const subId = CRATE_TO_SUBSYSTEM.get(crateName);
      if (subId) selection.setSelectedId(subId);
      selection.openCrateProof(next, { scrollIntoView: false });
    } else {
      setLocalExpanded(next);
    }
  };

  const activeCrateObj = expandedCrate
    ? ratchet?.crates.find((c) => c.name === expandedCrate) ?? null
    : null;
  const activeProofUrl = activeCrateObj?.proof_source ?? null;

  useEffect(() => {
    setFullFileMode(false);
  }, [expandedCrate]);

  useEffect(() => {
    if (!activeProofUrl) return;
    if (proofCache[activeProofUrl]) {
      setProofError(null);
      return;
    }
    let cancelled = false;
    setLoadingProof(true);
    setProofError(null);
    loadText(activeProofUrl)
      .then((txt) => {
        if (!cancelled) {
          setProofCache((prev) => ({ ...prev, [activeProofUrl]: txt }));
          setLoadingProof(false);
        }
      })
      .catch((err) => {
        if (!cancelled) {
          setProofError(`Could not load ${activeProofUrl} (${(err as Error).message}).`);
          setLoadingProof(false);
        }
      });
    return () => {
      cancelled = true;
    };
  }, [activeProofUrl, proofCache]);

  const activeSubId = selection ? (selection.hoveredId ?? selection.selectedId) : null;
  const vurl = ratchet?.crates.find((c) => c.name === 'vurl');
  const vurlOk = crateOk(vurl);
  const allOk = allCratesOk(ratchet);
  const totals = ratchetTotals(ratchet);
  const totalTrusted = sumTrusted(totals?.trusted);
  const totalDiffCases = sumDifferentialCases(ratchet?.test262_suites);

  const maxBenchMs = Math.max(
    ...(ratchet?.vm_benchmarks ?? []).map((b) => Math.max(b.ast_ms, b.bytecode_ms)),
    1,
  );

  return (
    <section className="ch-status-section" id="ratchet">
      {/* Header + Evolving Verification Process Components */}
      <div className="ch-spec-row ch-spec-row-flush">
        <div className="ch-prose-col">
          <h2 className="ch-section-title">Browser Engine Components</h2>
          <p className="ch-prose-text">
            Twelve Rust crates implement URL parsing, W3C WebAuthn passkey ceremonies, JavaScript
            execution, Web IDL bindings, WebAssembly 1.0, and HTML/CSS core—compiled under{' '}
            <code>#![forbid(unsafe_code)]</code> and checked with Verus <code>--no-cheating</code>{' '}
            on every CI run.
          </p>
        </div>

        <div className="ch-artifact-col">
          <div className="ch-scope-note" data-testid="honesty-card">
            <h3 className="ch-subhead">Evolving Verification Process Components</h3>
            <p className="ch-prose-text">
              URL parsing, W3C WebAuthn ceremonies, ECMAScript, Web IDL capabilities, and
              WebAssembly 1.0 verify end-to-end today
              {totals
                ? ` (${totals.verified.toLocaleString('en-US')} queries, ${totalTrusted} trusted items)`
                : ''}
              . Browser kernel non-interference theorems, <code>rspec!</code> origin/cookie
              policies, Nanvix sandboxing, and full HTML/CSS layout remain in active development.
            </p>
          </div>
        </div>
      </div>

      {/* Full-Width 11-Crate Verification Ratchet Ledger */}
      {ratchet ? (
        <div className="ch-table-card">
          <table className="ch-table" data-testid="crates-table">
            <thead>
              <tr>
                <th>Module</th>
                <th>Verified contract</th>
                <th className="ch-num">Queries</th>
                <th className="ch-num">Trusted</th>
                <th className="ch-num">Verify</th>
                <th className="ch-num">Tests</th>
                <th>Code</th>
                <th>Artifacts</th>
              </tr>
            </thead>
            <tbody>
              {ratchet.crates.map((c) => {
                const t = trustedTotal(c);
                const ok = crateOk(c);
                const subId = CRATE_TO_SUBSYSTEM.get(c.name) ?? null;
                const isSubActive = Boolean(subId && activeSubId === subId);
                const isExpanded = expandedCrate === c.name;
                const showcaseMeta = ratchet.proof_showcase?.find((p) => p.crate === c.name);
                const repoFilePath = showcaseMeta?.file ?? c.proof_source ?? NR;
                const rawProofText = c.proof_source ? proofCache[c.proof_source] : undefined;
                const proofWin = rawProofText ? extractProofWindow(rawProofText, fullFileMode) : null;

                return (
                  <React.Fragment key={c.name}>
                    <tr
                      id={`crate-row-${c.name}`}
                      className="ch-crate-row-clickable"
                      data-testid={`crate-row-${c.name}`}
                      data-sub-active={isSubActive ? 'true' : undefined}
                      data-expanded={isExpanded ? 'true' : undefined}
                      onClick={(ev) => {
                        if ((ev.target as HTMLElement).closest('a, button')) return;
                        toggleCrateProof(c.name);
                      }}
                      onMouseEnter={() => {
                        if (subId && selection) selection.setHoveredId(subId);
                      }}
                      onMouseLeave={() => {
                        if (subId && selection) selection.setHoveredId(null);
                      }}
                    >
                      <td className="ch-mono ch-nowrap">
                        <span
                          className="ch-status-dot"
                          data-tone={ok ? 'proved' : 'fail'}
                          aria-hidden="true"
                        />
                        <strong>{c.name}</strong>
                      </td>
                      <td>
                        <div className="ch-cell-primary">{c.scope ?? NR}</div>
                        {c.theorem && <div className="ch-cell-sub">{c.theorem}</div>}
                      </td>
                      <td className="ch-mono ch-num" data-tone={ok ? 'proved' : 'fail'}>
                        {c.verified.toLocaleString('en-US')}
                      </td>
                      <td className="ch-mono ch-num" data-tone={t === 0 ? 'proved' : 'fail'}>
                        {t === null ? NR : t}
                      </td>
                      <td className="ch-mono ch-num">{c.verify_seconds}s</td>
                      <td className="ch-mono ch-num">
                        {c.tests_passed}/{c.tests_passed + c.tests_failed}
                      </td>
                      <td className="ch-mono ch-nowrap" data-testid={`crate-code-${c.name}`}>
                        {c.path ? (
                          <Source href={treeUrl(c.path)}>
                            code <IconExternal size={11} />
                          </Source>
                        ) : (
                          NR
                        )}
                      </td>
                      <td className="ch-mono ch-nowrap">
                        {c.proof_source && (
                          <button
                            type="button"
                            className="ch-proof-toggle-btn"
                            aria-expanded={isExpanded}
                            data-testid={`toggle-proof-${c.name}`}
                            onClick={() => toggleCrateProof(c.name)}
                          >
                            {isExpanded ? 'hide ▴' : 'proof ▾'}
                          </button>
                        )}
                        {c.proof_source && c.log && ' · '}
                        {c.log && (
                          <Source href={c.log}>
                            log <IconExternal size={11} />
                          </Source>
                        )}
                      </td>
                    </tr>

                    {isExpanded && (
                      <tr className="ch-proof-expand-row" data-testid="crate-proof-row">
                        <td colSpan={8} className="ch-proof-expand-cell">
                          <div className="ch-inline-proof-contain">
                            <div className="ch-inline-proof-card">
                              <div className="ch-inline-proof-head">
                                <div className="ch-inline-proof-meta">
                                  {c.proof_source ? (
                                    <Source href={c.proof_source}>
                                      <strong data-testid="inline-proof-file">{repoFilePath}</strong>{' '}
                                      <IconExternal size={11} />
                                    </Source>
                                  ) : (
                                    <strong data-testid="inline-proof-file">{repoFilePath}</strong>
                                  )}
                                  <span className="ch-inline-proof-stats">
                                    {c.verified.toLocaleString('en-US')} verified · {c.verify_seconds}s
                                  </span>
                                </div>

                                <div className="ch-inline-proof-actions">
                                  {proofWin && (
                                    <button
                                      type="button"
                                      className="ch-inline-proof-mode-btn"
                                      data-testid="inline-proof-toggle-full"
                                      onClick={() => setFullFileMode((prev) => !prev)}
                                    >
                                      {fullFileMode
                                        ? 'Show proof excerpt'
                                        : `Full file (${proofWin.totalLines.toLocaleString('en-US')} lines)`}
                                    </button>
                                  )}
                                  <a
                                    className="ch-mono-link"
                                    href={`workbench.html?crate=${encodeURIComponent(c.name)}`}
                                    data-testid="inline-proof-open-workbench"
                                  >
                                    Proof workbench <IconArrowRight size={11} />
                                  </a>
                                </div>
                              </div>

                              <div className="ch-inline-proof-code" data-testid="inline-proof-source">
                                {loadingProof && !proofWin ? (
                                  <div className="ch-code-empty">Fetching {c.proof_source}…</div>
                                ) : proofError ? (
                                  <div className="ch-code-empty">{proofError}</div>
                                ) : proofWin ? (
                                  proofWin.lines.map((lineText, i) => {
                                    const lineNo = proofWin.startLine + i;
                                    const isClause = VERUS_CLAUSE_RE.test(lineText);
                                    return (
                                      <div
                                        key={lineNo}
                                        className="ch-code-row ch-code-row-plain"
                                        data-verus-clause={isClause ? 'true' : undefined}
                                      >
                                        <span className="ch-lineno">{lineNo}</span>
                                        <span className="ch-code-text">{lineText || '\u00a0'}</span>
                                      </div>
                                    );
                                  })
                                ) : (
                                  <div className="ch-code-empty">{NR}</div>
                                )}
                              </div>
                            </div>
                          </div>
                        </td>
                      </tr>
                    )}
                  </React.Fragment>
                );
              })}
            </tbody>
            {totals && (
              <tfoot>
                <tr className="ch-total-row">
                  <td className="ch-mono">Total</td>
                  <td>
                    {allOk
                      ? 'All crates verified with zero errors and zero unsafe code'
                      : 'Some crates fail a proof, trust, or test check'}
                  </td>
                  <td className="ch-mono ch-num" data-tone={allOk ? 'proved' : 'fail'}>
                    {totals.verified.toLocaleString('en-US')}
                  </td>
                  <td className="ch-mono ch-num" data-tone={totalTrusted === 0 ? 'proved' : 'fail'}>
                    {totalTrusted ?? NR}
                  </td>
                  <td className="ch-mono ch-num">{totals.verify_seconds}s</td>
                  <td className="ch-mono ch-num">
                    {totals.tests_passed}/{totals.tests_passed + totals.tests_failed}
                  </td>
                  <td className="ch-mono ch-nowrap">
                    <Source href={treeUrl('browser')}>
                      browser/ <IconExternal size={11} />
                    </Source>
                  </td>
                  <td className="ch-mono">
                    <Source href="browser/ratchet.json">ratchet.json</Source>
                  </td>
                </tr>
              </tfoot>
            )}
          </table>
        </div>
      ) : (
        <div className="ch-disclosure-card" data-testid="crates-table-missing">
          <h3>Ratchet telemetry not loaded</h3>
          <p>Per-crate verification counts: {NR}.</p>
        </div>
      )}

      {/* Secondary Engineering Deep-Dives (Collapsed by Default) */}
      <div className="ch-drawer-stack">
        <details className="ch-drawer" data-testid="bench-drawer">
          <summary className="ch-drawer-summary">
            <span className="ch-drawer-title">
              Conformance suites &amp; bytecode VM benchmarks
            </span>
            <span className="ch-drawer-meta">
              {ratchet?.vm_benchmarks_geomean_speedup !== undefined
                ? `${ratchet.vm_benchmarks_geomean_speedup}× VM speedup`
                : NR}
              {totalDiffCases !== null
                ? ` · ${totalDiffCases.toLocaleString('en-US')} diff cases`
                : ''}
            </span>
            <IconChevron size={15} className="ch-drawer-chev" />
          </summary>

          <div className="ch-drawer-body">
            <div className="ch-two-col-equal">
              <div className="ch-col">
                {ratchet?.vm_benchmarks && ratchet.vm_benchmarks.length > 0 && (
                  <div className="ch-block" data-testid="vm-benchmarks">
                    <div className="ch-block-head">
                      <h3>Bytecode VM vs. AST interpreter</h3>
                      <span className="ch-mono ch-accent-text">
                        {ratchet.vm_benchmarks_geomean_speedup !== undefined
                          ? `${ratchet.vm_benchmarks_geomean_speedup}× geomean`
                          : NR}
                      </span>
                    </div>

                    <div className="ch-table-card">
                      <table className="ch-table ch-table-compact">
                        <thead>
                          <tr>
                            <th>Benchmark</th>
                            <th>AST vs. VM</th>
                            <th className="ch-num">AST</th>
                            <th className="ch-num">VM</th>
                            <th className="ch-num">Speedup</th>
                            <th className="ch-num">Equal</th>
                          </tr>
                        </thead>
                        <tbody>
                          {ratchet.vm_benchmarks.map((b) => (
                            <tr key={b.name}>
                              <td className="ch-mono ch-nowrap">{b.name}</td>
                              <td className="ch-bar-cell">
                                <div className="ch-bench-bars">
                                  <div
                                    className="ch-bench-bar ch-bench-ast"
                                    style={{ width: `${(b.ast_ms / maxBenchMs) * 100}%` }}
                                    title={`AST interpreter: ${b.ast_ms.toFixed(2)} ms`}
                                  />
                                  <div
                                    className="ch-bench-bar ch-bench-vm"
                                    style={{ width: `${(b.bytecode_ms / maxBenchMs) * 100}%` }}
                                    title={`Bytecode VM: ${b.bytecode_ms.toFixed(2)} ms`}
                                  />
                                </div>
                              </td>
                              <td className="ch-mono ch-num">{b.ast_ms.toFixed(1)}ms</td>
                              <td className="ch-mono ch-num">{b.bytecode_ms.toFixed(1)}ms</td>
                              <td className="ch-mono ch-num ch-accent-text">{b.speedup}×</td>
                              <td
                                className="ch-mono ch-num"
                                data-tone={b.result_verified_equal ? 'proved' : 'fail'}
                              >
                                {b.result_verified_equal ? 'equal' : 'mismatch'}
                              </td>
                            </tr>
                          ))}
                        </tbody>
                      </table>
                    </div>
                  </div>
                )}

                <div className="ch-contract-box">
                  <div className="ch-contract-title">vjs fuel &amp; explicit refusal contract</div>
                  <pre className="ch-contract-code" data-testid="fuel-theorem">
                    {FUEL_THEOREM}
                  </pre>
                </div>
              </div>

              <div className="ch-col">
                {ratchet?.test262_suites && ratchet.test262_suites.length > 0 && (
                  <div className="ch-block" data-testid="suites-table">
                    <div className="ch-block-head">
                      <h3>Conformance &amp; differential suites</h3>
                      <span className="ch-mono ch-muted">
                        {totalDiffCases !== null
                          ? `${totalDiffCases.toLocaleString('en-US')} differential cases`
                          : NR}
                      </span>
                    </div>
                    <div className="ch-table-card">
                      <table className="ch-table ch-table-compact">
                        <thead>
                          <tr>
                            <th>Suite</th>
                            <th className="ch-num">Pass</th>
                            <th className="ch-num">Diff cases</th>
                          </tr>
                        </thead>
                        <tbody>
                          {ratchet.test262_suites.map((s) => (
                            <tr key={`${s.step}-${s.suite}`}>
                              <td>{s.suite}</td>
                              <td className="ch-mono ch-num ch-nowrap" data-tone="proved">
                                {s.passed}/{s.total}
                              </td>
                              <td className="ch-mono ch-num ch-nowrap">
                                {typeof s.differential_cases === 'number'
                                  ? s.differential_cases.toLocaleString('en-US')
                                  : '—'}
                              </td>
                            </tr>
                          ))}
                        </tbody>
                      </table>
                    </div>
                  </div>
                )}
              </div>
            </div>
          </div>
        </details>

        <details className="ch-drawer" data-testid="dag-drawer">
          <summary className="ch-drawer-summary">
            <span className="ch-drawer-title">vurl obligation dependency graph</span>
            <span className="ch-drawer-meta" data-tone={vurl ? (vurlOk ? 'proved' : 'fail') : 'neutral'}>
              {vurl ? (vurlOk ? 'WHATWG URL · verified' : 'WHATWG URL · check failed') : NR}
            </span>
            <IconChevron size={15} className="ch-drawer-chev" />
          </summary>

          <div className="ch-drawer-body">
            {vurl ? (
              <ProofDag nodes={VURL_DAG_NODES} edges={VURL_DAG_EDGES} verified={vurlOk} />
            ) : (
              <div className="ch-disclosure-card">
                <h3>Obligation graph unavailable</h3>
                <p>The dependency graph draws only from live browser/ratchet.json data.</p>
              </div>
            )}
          </div>
        </details>

        <details className="ch-drawer" data-testid="tradeoffs-drawer">
          <summary className="ch-drawer-summary">
            <span className="ch-drawer-title">Architectural tradeoffs &amp; residual risks</span>
            <span className="ch-drawer-meta">{TRADEOFFS.length} decisions</span>
            <IconChevron size={15} className="ch-drawer-chev" />
          </summary>

          <div className="ch-drawer-body">
            <div className="ch-table-card" data-testid="tradeoffs">
              <table className="ch-table ch-table-compact">
                <thead>
                  <tr>
                    <th>Decision</th>
                    <th>What we give up</th>
                    <th>What we gain</th>
                    <th>Residual risk</th>
                  </tr>
                </thead>
                <tbody>
                  {TRADEOFFS.map((t, idx) => (
                    <tr key={idx}>
                      <td className="ch-cell-primary">{t.decision}</td>
                      <td>{t.givenUp}</td>
                      <td>{t.gained}</td>
                      <td>{t.residual}</td>
                    </tr>
                  ))}
                </tbody>
              </table>
            </div>
            <p className="ch-prose-note">
              Full review in{' '}
              <Source href={blobUrl('docs/vjs-plan-review.md')}>docs/vjs-plan-review.md §1</Source>.
            </p>
          </div>
        </details>
      </div>
    </section>
  );
};

export default SectionStatus;
