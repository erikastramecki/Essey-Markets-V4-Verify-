export const MANIFEST_KEY_ENV: string;
export function manifestKeyDir(
  ownKeyEnv: string[],
  env?: Record<string, string | undefined>,
  repo?: string,
): string | undefined;
export function manifestKey(
  name: string,
  built: { r1cs: string; dir: string },
  keyDir: string,
  opts?: { manifest?: string; exportVk?: (zkey: string, vkeyPath: string) => void },
): { zkey: string; vkeyPath: string };
export function devKeyIsStale(keyDir: string, name: string, r1csHash: string): boolean;
export function makeDevKey(
  keyDir: string,
  name: string,
  key: { r1cs: string; r1csHash: string; ptau: string; vkeyPath: string; label: string },
  snarkjs: (args: string[]) => void,
): void;
