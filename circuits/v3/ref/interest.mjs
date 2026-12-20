// Reference for circuits/v3/lib/interest.circom and divrem.circom.
// The ceiling matches essey_sui::interest::owed. The circuit floors term_ms to
// whole seconds first, then calls that formula with start_s = 0.

export const U64 = (1n << 64n) - 1n;
export const BPS = 10_000n;
export const YEAR_S = 31_536_000n;
export const DENOM = BPS * YEAR_S;
export const MAX_TERM_MS = 90n * 86_400_000n;

// num = q*den + r, 0 <= r < den. BigInt division matches Move's truncating u256 division.
export function divrem(num, den) {
  if (den <= 0n) throw new Error("divisor must be positive");
  if (num < 0n) throw new Error("numerator must be non-negative");
  return { q: num / den, r: num % den };
}

// essey_sui::interest::owed, including the u64 saturate.
export function owedMove(principal, rateBps, startS, nowS) {
  const elapsed = nowS > startS ? nowS - startS : 0n;
  const num = principal * rateBps * elapsed;
  const raw = principal + (num + DENOM - 1n) / DENOM;
  return raw > U64 ? U64 : raw;
}

// Circuit witness for Interest(). Throws no range error: callers check the bounds.
export function interestCircuit(principal, rateBps, termMs) {
  const { q: term_s, r: r_term } = divrem(termMs, 1000n);
  const num = principal * rateBps * term_s;
  const numAdj = num + DENOM - 1n;
  const { q: q_intr, r: r_intr } = divrem(numAdj, DENOM);
  return {
    q_term: term_s,
    r_term,
    q_intr,
    r_intr,
    term_s,
    owed: principal + q_intr,
    num,
    numAdj,
  };
}

export function interestInput(principal, rateBps, termMs) {
  const row = interestCircuit(principal, rateBps, termMs);
  return {
    row,
    input: {
      principal,
      rate_bps: rateBps,
      term_ms: termMs,
      q_term: row.q_term,
      r_term: row.r_term,
      q_intr: row.q_intr,
      r_intr: row.r_intr,
    },
  };
}
