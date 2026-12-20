// Arkworks compressed Groth16 bytes, the layout sui::groth16 reads.
// Same bit layout as proto/membership_circuit/tools/to-sui.mjs, which the in-repo
// membership proof tests already verify on chain. Spike-local copy so this script
// does not import a V2 package.

const Q = 21888242871839275222246405745257275088696311157297823662689037894645226208583n;

const le = (x, n) => {
  const o = new Uint8Array(n);
  let v = BigInt(x);
  for (let i = 0; i < n; i++) {
    o[i] = Number(v & 0xffn);
    v >>= 8n;
  }
  return o;
};

const g1 = ([x, y]) => {
  const b = le(x, 32);
  if (BigInt(y) > Q - BigInt(y)) b[31] |= 0x80;
  return b;
};

const g2 = ([[x0, x1], [y0, y1]]) => {
  const b = new Uint8Array([...le(x0, 32), ...le(x1, 32)]);
  const [c0, c1] = [BigInt(y0), BigInt(y1)];
  const [n0, n1] = [(Q - c0) % Q, (Q - c1) % Q];
  if (c1 > n1 || (c1 === n1 && c0 > n0)) b[63] |= 0x80;
  return b;
};

const hex = (u8) => Buffer.from(u8).toString("hex");

export const vkToSuiBytes = (vk) =>
  new Uint8Array([
    ...g1(vk.vk_alpha_1),
    ...g2(vk.vk_beta_2),
    ...g2(vk.vk_gamma_2),
    ...g2(vk.vk_delta_2),
    ...le(BigInt(vk.IC.length), 8),
    ...vk.IC.flatMap((p) => [...g1(p)]),
  ]);

export function toSuiBytes(vk, proof, pub) {
  const vkBytes = vkToSuiBytes(vk);
  const proofBytes = new Uint8Array([...g1(proof.pi_a), ...g2(proof.pi_b), ...g1(proof.pi_c)]);
  const pubBytes = new Uint8Array(pub.flatMap((s) => [...le(BigInt(s), 32)]));
  return {
    vk: hex(vkBytes),
    proof: hex(proofBytes),
    pub: hex(pubBytes),
    nPublic: pub.length,
  };
}
