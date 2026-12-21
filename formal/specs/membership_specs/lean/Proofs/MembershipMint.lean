import essey_v4_membership.Membership
import Proofs.MembershipBase

set_option maxRecDepth 8192

/-! M1, M2, M3, M9 of `membership.move`: a pass is built only after its proof verified against the module's own
verifying key, the `PassKey`'s current epoch and issuer key, and one of the two horizons of the clock; and every
pass the two mint functions return has the shape `Minted`. The theorems stop at "the verifier returned true";
none uses the Groth16 soundness axiom. Lean-only: `Membership` and `PassKey` have private fields and the
package has no spec accessor. -/
namespace Proofs.MembershipMint

open essey_v4_membership.Membership Proofs.MembershipBase

/-- The bytes of `VK` (membership.move:62), as the generator writes them inside `assert_proved`.
`formal/tools/check-step-complete-membership.sh` compares this list with the Move constant. -/
abbrev VK : List (BoundedNat (2^8)) :=
  [(199 : BoundedNat (2^8)), (226 : BoundedNat (2^8)), (83 : BoundedNat (2^8)), (214 : BoundedNat (2^8)),
    (219 : BoundedNat (2^8)), (176 : BoundedNat (2^8)), (179 : BoundedNat (2^8)), (101 : BoundedNat (2^8)),
    (177 : BoundedNat (2^8)), (87 : BoundedNat (2^8)), (117 : BoundedNat (2^8)), (174 : BoundedNat (2^8)),
    (159 : BoundedNat (2^8)), (138 : BoundedNat (2^8)), (160 : BoundedNat (2^8)), (255 : BoundedNat (2^8)),
    (204 : BoundedNat (2^8)), (28 : BoundedNat (2^8)), (140 : BoundedNat (2^8)), (222 : BoundedNat (2^8)),
    (11 : BoundedNat (2^8)), (215 : BoundedNat (2^8)), (164 : BoundedNat (2^8)), (232 : BoundedNat (2^8)),
    (192 : BoundedNat (2^8)), (179 : BoundedNat (2^8)), (118 : BoundedNat (2^8)), (176 : BoundedNat (2^8)),
    (217 : BoundedNat (2^8)), (41 : BoundedNat (2^8)), (82 : BoundedNat (2^8)), (164 : BoundedNat (2^8)),
    (68 : BoundedNat (2^8)), (210 : BoundedNat (2^8)), (97 : BoundedNat (2^8)), (94 : BoundedNat (2^8)),
    (189 : BoundedNat (2^8)), (162 : BoundedNat (2^8)), (51 : BoundedNat (2^8)), (225 : BoundedNat (2^8)),
    (65 : BoundedNat (2^8)), (244 : BoundedNat (2^8)), (202 : BoundedNat (2^8)), (10 : BoundedNat (2^8)),
    (18 : BoundedNat (2^8)), (112 : BoundedNat (2^8)), (225 : BoundedNat (2^8)), (38 : BoundedNat (2^8)),
    (150 : BoundedNat (2^8)), (128 : BoundedNat (2^8)), (178 : BoundedNat (2^8)), (5 : BoundedNat (2^8)),
    (7 : BoundedNat (2^8)), (213 : BoundedNat (2^8)), (95 : BoundedNat (2^8)), (104 : BoundedNat (2^8)),
    (114 : BoundedNat (2^8)), (84 : BoundedNat (2^8)), (10 : BoundedNat (2^8)), (246 : BoundedNat (2^8)),
    (193 : BoundedNat (2^8)), (188 : BoundedNat (2^8)), (36 : BoundedNat (2^8)), (36 : BoundedNat (2^8)),
    (219 : BoundedNat (2^8)), (161 : BoundedNat (2^8)), (41 : BoundedNat (2^8)), (138 : BoundedNat (2^8)),
    (151 : BoundedNat (2^8)), (39 : BoundedNat (2^8)), (255 : BoundedNat (2^8)), (57 : BoundedNat (2^8)),
    (43 : BoundedNat (2^8)), (111 : BoundedNat (2^8)), (127 : BoundedNat (2^8)), (72 : BoundedNat (2^8)),
    (179 : BoundedNat (2^8)), (232 : BoundedNat (2^8)), (142 : BoundedNat (2^8)), (32 : BoundedNat (2^8)),
    (207 : BoundedNat (2^8)), (146 : BoundedNat (2^8)), (91 : BoundedNat (2^8)), (112 : BoundedNat (2^8)),
    (36 : BoundedNat (2^8)), (190 : BoundedNat (2^8)), (153 : BoundedNat (2^8)), (146 : BoundedNat (2^8)),
    (211 : BoundedNat (2^8)), (187 : BoundedNat (2^8)), (250 : BoundedNat (2^8)), (232 : BoundedNat (2^8)),
    (130 : BoundedNat (2^8)), (10 : BoundedNat (2^8)), (9 : BoundedNat (2^8)), (7 : BoundedNat (2^8)),
    (237 : BoundedNat (2^8)), (246 : BoundedNat (2^8)), (146 : BoundedNat (2^8)), (217 : BoundedNat (2^8)),
    (92 : BoundedNat (2^8)), (189 : BoundedNat (2^8)), (222 : BoundedNat (2^8)), (70 : BoundedNat (2^8)),
    (221 : BoundedNat (2^8)), (218 : BoundedNat (2^8)), (94 : BoundedNat (2^8)), (247 : BoundedNat (2^8)),
    (212 : BoundedNat (2^8)), (34 : BoundedNat (2^8)), (67 : BoundedNat (2^8)), (103 : BoundedNat (2^8)),
    (121 : BoundedNat (2^8)), (68 : BoundedNat (2^8)), (92 : BoundedNat (2^8)), (94 : BoundedNat (2^8)),
    (102 : BoundedNat (2^8)), (0 : BoundedNat (2^8)), (106 : BoundedNat (2^8)), (66 : BoundedNat (2^8)),
    (118 : BoundedNat (2^8)), (30 : BoundedNat (2^8)), (31 : BoundedNat (2^8)), (18 : BoundedNat (2^8)),
    (239 : BoundedNat (2^8)), (222 : BoundedNat (2^8)), (0 : BoundedNat (2^8)), (24 : BoundedNat (2^8)),
    (194 : BoundedNat (2^8)), (18 : BoundedNat (2^8)), (243 : BoundedNat (2^8)), (174 : BoundedNat (2^8)),
    (183 : BoundedNat (2^8)), (133 : BoundedNat (2^8)), (228 : BoundedNat (2^8)), (151 : BoundedNat (2^8)),
    (18 : BoundedNat (2^8)), (231 : BoundedNat (2^8)), (169 : BoundedNat (2^8)), (53 : BoundedNat (2^8)),
    (51 : BoundedNat (2^8)), (73 : BoundedNat (2^8)), (170 : BoundedNat (2^8)), (241 : BoundedNat (2^8)),
    (37 : BoundedNat (2^8)), (93 : BoundedNat (2^8)), (251 : BoundedNat (2^8)), (49 : BoundedNat (2^8)),
    (183 : BoundedNat (2^8)), (191 : BoundedNat (2^8)), (96 : BoundedNat (2^8)), (114 : BoundedNat (2^8)),
    (58 : BoundedNat (2^8)), (72 : BoundedNat (2^8)), (13 : BoundedNat (2^8)), (146 : BoundedNat (2^8)),
    (147 : BoundedNat (2^8)), (147 : BoundedNat (2^8)), (142 : BoundedNat (2^8)), (25 : BoundedNat (2^8)),
    (146 : BoundedNat (2^8)), (95 : BoundedNat (2^8)), (177 : BoundedNat (2^8)), (29 : BoundedNat (2^8)),
    (254 : BoundedNat (2^8)), (255 : BoundedNat (2^8)), (1 : BoundedNat (2^8)), (172 : BoundedNat (2^8)),
    (20 : BoundedNat (2^8)), (46 : BoundedNat (2^8)), (31 : BoundedNat (2^8)), (209 : BoundedNat (2^8)),
    (86 : BoundedNat (2^8)), (101 : BoundedNat (2^8)), (217 : BoundedNat (2^8)), (217 : BoundedNat (2^8)),
    (89 : BoundedNat (2^8)), (131 : BoundedNat (2^8)), (151 : BoundedNat (2^8)), (212 : BoundedNat (2^8)),
    (50 : BoundedNat (2^8)), (147 : BoundedNat (2^8)), (186 : BoundedNat (2^8)), (75 : BoundedNat (2^8)),
    (77 : BoundedNat (2^8)), (134 : BoundedNat (2^8)), (38 : BoundedNat (2^8)), (136 : BoundedNat (2^8)),
    (90 : BoundedNat (2^8)), (33 : BoundedNat (2^8)), (66 : BoundedNat (2^8)), (45 : BoundedNat (2^8)),
    (6 : BoundedNat (2^8)), (35 : BoundedNat (2^8)), (93 : BoundedNat (2^8)), (0 : BoundedNat (2^8)),
    (180 : BoundedNat (2^8)), (247 : BoundedNat (2^8)), (239 : BoundedNat (2^8)), (47 : BoundedNat (2^8)),
    (149 : BoundedNat (2^8)), (164 : BoundedNat (2^8)), (159 : BoundedNat (2^8)), (206 : BoundedNat (2^8)),
    (142 : BoundedNat (2^8)), (185 : BoundedNat (2^8)), (162 : BoundedNat (2^8)), (181 : BoundedNat (2^8)),
    (142 : BoundedNat (2^8)), (12 : BoundedNat (2^8)), (221 : BoundedNat (2^8)), (186 : BoundedNat (2^8)),
    (35 : BoundedNat (2^8)), (240 : BoundedNat (2^8)), (121 : BoundedNat (2^8)), (91 : BoundedNat (2^8)),
    (168 : BoundedNat (2^8)), (232 : BoundedNat (2^8)), (177 : BoundedNat (2^8)), (167 : BoundedNat (2^8)),
    (131 : BoundedNat (2^8)), (14 : BoundedNat (2^8)), (224 : BoundedNat (2^8)), (166 : BoundedNat (2^8)),
    (8 : BoundedNat (2^8)), (0 : BoundedNat (2^8)), (0 : BoundedNat (2^8)), (0 : BoundedNat (2^8)),
    (0 : BoundedNat (2^8)), (0 : BoundedNat (2^8)), (0 : BoundedNat (2^8)), (0 : BoundedNat (2^8)),
    (161 : BoundedNat (2^8)), (11 : BoundedNat (2^8)), (213 : BoundedNat (2^8)), (252 : BoundedNat (2^8)),
    (32 : BoundedNat (2^8)), (243 : BoundedNat (2^8)), (191 : BoundedNat (2^8)), (39 : BoundedNat (2^8)),
    (235 : BoundedNat (2^8)), (165 : BoundedNat (2^8)), (118 : BoundedNat (2^8)), (111 : BoundedNat (2^8)),
    (121 : BoundedNat (2^8)), (78 : BoundedNat (2^8)), (187 : BoundedNat (2^8)), (114 : BoundedNat (2^8)),
    (107 : BoundedNat (2^8)), (51 : BoundedNat (2^8)), (113 : BoundedNat (2^8)), (230 : BoundedNat (2^8)),
    (206 : BoundedNat (2^8)), (129 : BoundedNat (2^8)), (203 : BoundedNat (2^8)), (250 : BoundedNat (2^8)),
    (37 : BoundedNat (2^8)), (247 : BoundedNat (2^8)), (198 : BoundedNat (2^8)), (52 : BoundedNat (2^8)),
    (152 : BoundedNat (2^8)), (65 : BoundedNat (2^8)), (70 : BoundedNat (2^8)), (143 : BoundedNat (2^8)),
    (227 : BoundedNat (2^8)), (205 : BoundedNat (2^8)), (34 : BoundedNat (2^8)), (41 : BoundedNat (2^8)),
    (66 : BoundedNat (2^8)), (221 : BoundedNat (2^8)), (215 : BoundedNat (2^8)), (241 : BoundedNat (2^8)),
    (22 : BoundedNat (2^8)), (44 : BoundedNat (2^8)), (51 : BoundedNat (2^8)), (226 : BoundedNat (2^8)),
    (34 : BoundedNat (2^8)), (201 : BoundedNat (2^8)), (71 : BoundedNat (2^8)), (58 : BoundedNat (2^8)),
    (99 : BoundedNat (2^8)), (217 : BoundedNat (2^8)), (127 : BoundedNat (2^8)), (199 : BoundedNat (2^8)),
    (158 : BoundedNat (2^8)), (82 : BoundedNat (2^8)), (248 : BoundedNat (2^8)), (9 : BoundedNat (2^8)),
    (179 : BoundedNat (2^8)), (6 : BoundedNat (2^8)), (143 : BoundedNat (2^8)), (252 : BoundedNat (2^8)),
    (209 : BoundedNat (2^8)), (39 : BoundedNat (2^8)), (165 : BoundedNat (2^8)), (4 : BoundedNat (2^8)),
    (97 : BoundedNat (2^8)), (168 : BoundedNat (2^8)), (66 : BoundedNat (2^8)), (143 : BoundedNat (2^8)),
    (119 : BoundedNat (2^8)), (124 : BoundedNat (2^8)), (95 : BoundedNat (2^8)), (137 : BoundedNat (2^8)),
    (227 : BoundedNat (2^8)), (65 : BoundedNat (2^8)), (60 : BoundedNat (2^8)), (181 : BoundedNat (2^8)),
    (128 : BoundedNat (2^8)), (133 : BoundedNat (2^8)), (163 : BoundedNat (2^8)), (185 : BoundedNat (2^8)),
    (146 : BoundedNat (2^8)), (224 : BoundedNat (2^8)), (184 : BoundedNat (2^8)), (88 : BoundedNat (2^8)),
    (221 : BoundedNat (2^8)), (245 : BoundedNat (2^8)), (232 : BoundedNat (2^8)), (206 : BoundedNat (2^8)),
    (124 : BoundedNat (2^8)), (196 : BoundedNat (2^8)), (198 : BoundedNat (2^8)), (38 : BoundedNat (2^8)),
    (70 : BoundedNat (2^8)), (126 : BoundedNat (2^8)), (5 : BoundedNat (2^8)), (2 : BoundedNat (2^8)),
    (145 : BoundedNat (2^8)), (170 : BoundedNat (2^8)), (122 : BoundedNat (2^8)), (159 : BoundedNat (2^8)),
    (17 : BoundedNat (2^8)), (249 : BoundedNat (2^8)), (234 : BoundedNat (2^8)), (113 : BoundedNat (2^8)),
    (175 : BoundedNat (2^8)), (129 : BoundedNat (2^8)), (67 : BoundedNat (2^8)), (76 : BoundedNat (2^8)),
    (161 : BoundedNat (2^8)), (89 : BoundedNat (2^8)), (224 : BoundedNat (2^8)), (25 : BoundedNat (2^8)),
    (230 : BoundedNat (2^8)), (131 : BoundedNat (2^8)), (137 : BoundedNat (2^8)), (202 : BoundedNat (2^8)),
    (31 : BoundedNat (2^8)), (163 : BoundedNat (2^8)), (114 : BoundedNat (2^8)), (93 : BoundedNat (2^8)),
    (191 : BoundedNat (2^8)), (144 : BoundedNat (2^8)), (172 : BoundedNat (2^8)), (215 : BoundedNat (2^8)),
    (73 : BoundedNat (2^8)), (36 : BoundedNat (2^8)), (145 : BoundedNat (2^8)), (170 : BoundedNat (2^8)),
    (125 : BoundedNat (2^8)), (177 : BoundedNat (2^8)), (79 : BoundedNat (2^8)), (166 : BoundedNat (2^8)),
    (31 : BoundedNat (2^8)), (252 : BoundedNat (2^8)), (146 : BoundedNat (2^8)), (139 : BoundedNat (2^8)),
    (253 : BoundedNat (2^8)), (133 : BoundedNat (2^8)), (142 : BoundedNat (2^8)), (122 : BoundedNat (2^8)),
    (58 : BoundedNat (2^8)), (174 : BoundedNat (2^8)), (56 : BoundedNat (2^8)), (25 : BoundedNat (2^8)),
    (75 : BoundedNat (2^8)), (194 : BoundedNat (2^8)), (111 : BoundedNat (2^8)), (38 : BoundedNat (2^8)),
    (24 : BoundedNat (2^8)), (229 : BoundedNat (2^8)), (80 : BoundedNat (2^8)), (174 : BoundedNat (2^8)),
    (121 : BoundedNat (2^8)), (45 : BoundedNat (2^8)), (220 : BoundedNat (2^8)), (65 : BoundedNat (2^8)),
    (24 : BoundedNat (2^8)), (131 : BoundedNat (2^8)), (21 : BoundedNat (2^8)), (141 : BoundedNat (2^8)),
    (60 : BoundedNat (2^8)), (239 : BoundedNat (2^8)), (169 : BoundedNat (2^8)), (152 : BoundedNat (2^8)),
    (33 : BoundedNat (2^8)), (22 : BoundedNat (2^8)), (40 : BoundedNat (2^8)), (78 : BoundedNat (2^8)),
    (46 : BoundedNat (2^8)), (221 : BoundedNat (2^8)), (108 : BoundedNat (2^8)), (141 : BoundedNat (2^8)),
    (218 : BoundedNat (2^8)), (125 : BoundedNat (2^8)), (12 : BoundedNat (2^8)), (235 : BoundedNat (2^8)),
    (172 : BoundedNat (2^8)), (216 : BoundedNat (2^8)), (249 : BoundedNat (2^8)), (132 : BoundedNat (2^8)),
    (37 : BoundedNat (2^8)), (172 : BoundedNat (2^8)), (1 : BoundedNat (2^8)), (211 : BoundedNat (2^8)),
    (221 : BoundedNat (2^8)), (207 : BoundedNat (2^8)), (196 : BoundedNat (2^8)), (95 : BoundedNat (2^8)),
    (107 : BoundedNat (2^8)), (31 : BoundedNat (2^8)), (8 : BoundedNat (2^8)), (168 : BoundedNat (2^8)),
    (198 : BoundedNat (2^8)), (174 : BoundedNat (2^8)), (131 : BoundedNat (2^8)), (220 : BoundedNat (2^8)),
    (195 : BoundedNat (2^8)), (114 : BoundedNat (2^8)), (199 : BoundedNat (2^8)), (51 : BoundedNat (2^8)),
    (95 : BoundedNat (2^8)), (164 : BoundedNat (2^8)), (187 : BoundedNat (2^8)), (251 : BoundedNat (2^8)),
    (72 : BoundedNat (2^8)), (241 : BoundedNat (2^8)), (79 : BoundedNat (2^8)), (54 : BoundedNat (2^8)),
    (146 : BoundedNat (2^8)), (209 : BoundedNat (2^8)), (74 : BoundedNat (2^8)), (109 : BoundedNat (2^8)),
    (68 : BoundedNat (2^8)), (51 : BoundedNat (2^8)), (49 : BoundedNat (2^8)), (55 : BoundedNat (2^8)),
    (45 : BoundedNat (2^8)), (153 : BoundedNat (2^8)), (106 : BoundedNat (2^8)), (46 : BoundedNat (2^8)),
    (123 : BoundedNat (2^8)), (179 : BoundedNat (2^8)), (236 : BoundedNat (2^8)), (140 : BoundedNat (2^8)),
    (21 : BoundedNat (2^8)), (140 : BoundedNat (2^8)), (88 : BoundedNat (2^8)), (127 : BoundedNat (2^8)),
    (122 : BoundedNat (2^8)), (17 : BoundedNat (2^8)), (205 : BoundedNat (2^8)), (183 : BoundedNat (2^8)),
    (227 : BoundedNat (2^8)), (175 : BoundedNat (2^8)), (14 : BoundedNat (2^8)), (151 : BoundedNat (2^8)),
    (245 : BoundedNat (2^8)), (128 : BoundedNat (2^8)), (69 : BoundedNat (2^8)), (4 : BoundedNat (2^8)),
    (138 : BoundedNat (2^8)), (124 : BoundedNat (2^8)), (106 : BoundedNat (2^8)), (58 : BoundedNat (2^8)),
    (155 : BoundedNat (2^8)), (208 : BoundedNat (2^8)), (105 : BoundedNat (2^8)), (245 : BoundedNat (2^8)),
    (182 : BoundedNat (2^8)), (208 : BoundedNat (2^8)), (84 : BoundedNat (2^8)), (175 : BoundedNat (2^8)),
    (255 : BoundedNat (2^8)), (156 : BoundedNat (2^8)), (183 : BoundedNat (2^8)), (134 : BoundedNat (2^8))]

/-- The prepared key every membership verification uses (membership.move:294). -/
noncomputable abbrev pvk : _root_.Groth16.PreparedVerifyingKey :=
  _root_.Groth16.prepare_verifying_key _root_.Groth16.bn254 VK

/-- The public lanes of one verification at horizon `h` (membership.move:296-297): the key's own epoch and
issuer point go in lanes 4, 5 and 6. -/
noncomputable abbrev lanes (key : PassKey) (tag context nonce : BoundedNat (2^256)) (h : BoundedNat (2^64)) :
    List (BoundedNat (2^8)) :=
  input_lanes tag context h key.epoch key.ax key.ay nonce

/-- The verifier returned true for the near or the far horizon of the clock (membership.move:295-298). -/
def Verified (key : PassKey) (tag context nonce : BoundedNat (2^256)) (proof : List (BoundedNat (2^8)))
    (clock : _root_.Clock.Clock) : Prop :=
  verify pvk (lanes key tag context nonce (horizons (_root_.Clock.timestamp_ms clock)).1) proof = true ∨
    verify pvk (lanes key tag context nonce (horizons (_root_.Clock.timestamp_ms clock)).2) proof = true

/-- M9: both verifications ran to the end, whichever one passed. -/
def BothRan (key : PassKey) (tag context nonce : BoundedNat (2^256)) (proof : List (BoundedNat (2^8)))
    (clock : _root_.Clock.Clock) : Prop :=
  verify.aborts pvk (lanes key tag context nonce (horizons (_root_.Clock.timestamp_ms clock)).1) proof = .NoAbort ∧
    verify.aborts pvk (lanes key tag context nonce (horizons (_root_.Clock.timestamp_ms clock)).2) proof = .NoAbort

theorem assert_proved_verified (key : PassKey) (tag context nonce : BoundedNat (2^256))
    (proof : List (BoundedNat (2^8))) (clock : _root_.Clock.Clock)
    (h : assert_proved.aborts key tag context nonce proof clock = .NoAbort) :
    Verified key tag context nonce proof clock ∧ BothRan key tag context nonce proof clock := by
  have hcv : check_version.aborts key = .NoAbort := by
    revert h
    unfold assert_proved.aborts
    cases check_version.aborts key <;> simp
  unfold assert_proved.aborts at h
  rw [hcv] at h
  replace h : assert_proved.aborts.cont_0 key VK tag context nonce proof clock = .NoAbort := h
  unfold assert_proved.aborts.cont_0 at h
  dsimp only at h
  unfold Verified BothRan
  by_cases hp : _root_.Groth16.prepare_verifying_key.aborts _root_.Groth16.bn254 VK = true
  case pos => rw [if_pos hp] at h; cases h
  rw [if_neg hp] at h
  cases hck : _root_.Clock.timestamp_ms.aborts clock with
  | Aborted c => rw [hck] at h; cases h
  | NoAbort =>
    rw [hck] at h
    dsimp only at h
    cases hhz : horizons.aborts (_root_.Clock.timestamp_ms clock) with
    | Aborted c => rw [hhz] at h; cases h
    | NoAbort =>
      rw [hhz] at h
      dsimp only at h
      generalize horizons (_root_.Clock.timestamp_ms clock) = hz at h ⊢
      obtain ⟨near, far⟩ := hz
      dsimp only at h ⊢
      rw [show input_lanes.aborts tag context near key.epoch key.ax key.ay nonce = .NoAbort from rfl] at h
      dsimp only at h
      cases hv1 : verify.aborts pvk (lanes key tag context nonce near) proof with
      | Aborted c => rw [hv1] at h; cases h
      | NoAbort =>
        rw [hv1] at h
        dsimp only at h
        rw [show input_lanes.aborts tag context far key.epoch key.ax key.ay nonce = .NoAbort from rfl] at h
        dsimp only at h
        cases hv2 : verify.aborts pvk (lanes key tag context nonce far) proof with
        | Aborted c => rw [hv2] at h; cases h
        | NoAbort =>
          rw [hv2] at h
          dsimp only at h
          refine ⟨?_, rfl, rfl⟩
          cases hn : verify pvk (lanes key tag context nonce near) proof with
          | true => exact Or.inl rfl
          | false =>
            rw [hn] at h
            cases hf : verify pvk (lanes key tag context nonce far) proof with
            | true => exact Or.inr rfl
            | false => rw [hf] at h; cases h

/-- The bytes a pass from `from_proof` is bound to (membership.move:162-171): the 32 bytes of `n0` in domain 2,
the sender's address in domains 1 and 3. -/
noncomputable def bindOf (n0 : _root_.MoveOption.MoveOption (BoundedNat (2^256))) (domain : BoundedNat (2^8))
    (ctx : _root_.Tx_context.TxContext) (world : World) : List (BoundedNat (2^8)) :=
  if BoundedNat.eq domain 2 = true then
    _root_.Address.to_bytes (_root_.Address.from_u256 (_root_.MoveOption.borrow (BoundedNat (2^256)) n0) world).1
  else _root_.Address.to_bytes (_root_.Tx_context.sender ctx)

/-- M3: the shape of every pass the package builds outside tests. -/
def Minted (m : Membership) : Prop :=
  (m.n0.vec ≠ [] ↔ m.domain.val = 2) ∧ (m.seal_.vec ≠ [] ↔ m.domain.val = 4) ∧
    (m.domain.val = 3 → m.role.val = 1) ∧ m.tag.val < R ∧ m.nonce.val < R

/-- The last step of `from_proof` (membership.move:172): the context hash was computable and the proof verified
for it. -/
theorem from_proof_tail (key : PassKey) (tag : BoundedNat (2^256)) (proof : List (BoundedNat (2^8)))
    (room : _root_.Object.ID) (n0 : _root_.MoveOption.MoveOption (BoundedNat (2^256))) (nonce : BoundedNat (2^256))
    (domain : BoundedNat (2^8)) (clock : _root_.Clock.Clock) (bind : List (BoundedNat (2^8))) (world : World)
    (h : from_proof.aborts.cont_0.cont_0.cont_0.cont_0 key tag proof room n0 nonce domain clock bind world
      = .NoAbort) :
    Verified key tag (context_of (BoundedNat.convert domain) room bind) nonce proof clock := by
  unfold from_proof.aborts.cont_0.cont_0.cont_0.cont_0 at h
  dsimp only at h
  cases hctx : context_of.aborts (BoundedNat.convert domain) room bind with
  | Aborted c => rw [hctx] at h; cases h
  | NoAbort =>
    rw [hctx] at h
    dsimp only at h
    cases hap : assert_proved.aborts key tag (context_of (BoundedNat.convert domain) room bind) nonce proof clock with
    | Aborted c => rw [hap] at h; cases h
    | NoAbort => exact (assert_proved_verified _ _ _ _ _ _ hap).1

/-- M1: a `from_proof` that returns checked the field bounds and the binding shape of its domain, and the proof
verified under the key's current epoch and issuer key for the context of that domain, room and binding. -/
theorem from_proof_checks (key : PassKey) (tag : BoundedNat (2^256)) (proof : List (BoundedNat (2^8)))
    (room : _root_.Object.ID) (n0 : _root_.MoveOption.MoveOption (BoundedNat (2^256))) (nonce : BoundedNat (2^256))
    (domain : BoundedNat (2^8)) (clock : _root_.Clock.Clock) (ctx : _root_.Tx_context.TxContext) (world : World)
    (h : from_proof.aborts key tag proof room n0 nonce domain clock ctx world = .NoAbort) :
    tag.val < R ∧ nonce.val < R ∧ (domain.val = 1 ∨ domain.val = 2 ∨ domain.val = 3) ∧
      (n0.vec ≠ [] ↔ domain.val = 2) ∧
      (domain.val = 2 → (_root_.MoveOption.borrow (BoundedNat (2^256)) n0).val < R) ∧
      (domain.val = 3 → key.role.val = 1) ∧
      Verified key tag (context_of (BoundedNat.convert domain) room (bindOf n0 domain ctx world)) nonce proof
        clock := by
  unfold from_proof.aborts at h
  dsimp only at h
  by_cases c1 : BoundedNat.lt tag RBig = true
  case neg => rw [if_neg c1] at h; cases h
  rw [if_pos c1] at h
  by_cases c2 : BoundedNat.lt nonce RBig = true
  case neg => rw [if_neg c2] at h; cases h
  rw [if_pos c2] at h
  by_cases c3 : (if BoundedNat.eq domain 1 = true then true
      else if BoundedNat.eq domain 2 = true then true else BoundedNat.eq domain 3) = true
  case neg => rw [if_neg c3] at h; cases h
  rw [if_pos c3] at h
  simp only [lt_dec, r_val, decide_eq_true_eq] at c1 c2
  have hdom : domain.val = 1 ∨ domain.val = 2 ∨ domain.val = 3 := by
    simp only [eq_dec, v8_1, v8_2, v8_3] at c3
    by_cases d1 : domain.val = 1
    · exact Or.inl d1
    · by_cases d2 : domain.val = 2
      · exact Or.inr (Or.inl d2)
      · simp [d1, d2] at c3
        exact Or.inr (Or.inr c3)
  simp only [_root_.MoveOption.is_some.aborts, _root_.MoveOption.is_none.aborts] at h
  unfold bindOf
  by_cases c4 : BoundedNat.eq domain 2 = true
  · rw [if_pos c4] at h ⊢
    have d2 : domain.val = 2 := by simpa [eq_dec, v8_2] using c4
    by_cases c5 : _root_.MoveOption.is_some (BoundedNat (2^256)) n0 = true
    case neg => rw [if_neg c5] at h; cases h
    rw [if_pos c5] at h
    cases hb : _root_.MoveOption.borrow.aborts (BoundedNat (2^256)) n0 with
    | Aborted c => rw [hb] at h; cases h
    | NoAbort =>
      rw [hb] at h
      dsimp only at h
      by_cases c6 : BoundedNat.lt (_root_.MoveOption.borrow (BoundedNat (2^256)) n0) RBig = true
      case neg => rw [if_neg c6] at h; cases h
      rw [if_pos c6] at h
      have hn0 : n0.vec ≠ [] := by
        intro e
        simp [_root_.MoveOption.is_some, _root_.MoveVector.is_empty, e] at c5
      simp only [lt_dec, r_val, decide_eq_true_eq] at c6
      refine ⟨c1, c2, hdom, ⟨fun _ => d2, fun _ => hn0⟩, fun _ => c6, fun d3 => by omega, ?_⟩
      exact from_proof_tail _ _ _ _ _ _ _ _ _ _ h
  · rw [if_neg c4] at h ⊢
    have d2 : domain.val ≠ 2 := by simpa [eq_dec, v8_2] using c4
    by_cases c5 : _root_.MoveOption.is_none (BoundedNat (2^256)) n0 = true
    case neg => rw [if_neg c5] at h; cases h
    rw [if_pos c5] at h
    have hn0 : n0.vec = [] := by simpa [_root_.MoveOption.is_none, _root_.MoveVector.is_empty] using c5
    have hrole : domain.val = 3 → key.role.val = 1 := by
      intro d3
      have c7 : BoundedNat.eq domain 3 = true := by simp [eq_dec, v8_3, d3]
      rw [if_pos c7] at h
      by_cases c8 : BoundedNat.eq key.role 1 = true
      · simpa [eq_dec, v8_1] using c8
      · rw [if_neg c8] at h; cases h
    have htail : from_proof.aborts.cont_0.cont_0.cont_0.cont_2.cont_0 key tag proof room n0 nonce domain clock ctx
        world = .NoAbort := by
      by_cases c7 : BoundedNat.eq domain 3 = true
      · rw [if_pos c7] at h
        by_cases c8 : BoundedNat.eq key.role 1 = true
        · rw [if_pos c8] at h; exact h
        · rw [if_neg c8] at h; cases h
      · rw [if_neg c7] at h; exact h
    refine ⟨c1, c2, hdom, ⟨fun hne => absurd hn0 hne, fun d => absurd d d2⟩, fun d => absurd d d2, hrole, ?_⟩
    unfold from_proof.aborts.cont_0.cont_0.cont_0.cont_2.cont_0 at htail
    exact from_proof_tail _ _ _ _ _ _ _ _ _ _ htail

/-- M1: the pass a returning `from_proof` builds (membership.move:173): the caller's fields, the key's role, no
seal context. -/
theorem from_proof_val (key : PassKey) (tag : BoundedNat (2^256)) (proof : List (BoundedNat (2^8)))
    (room : _root_.Object.ID) (n0 : _root_.MoveOption.MoveOption (BoundedNat (2^256))) (nonce : BoundedNat (2^256))
    (domain : BoundedNat (2^8)) (clock : _root_.Clock.Clock) (ctx : _root_.Tx_context.TxContext) (world : World)
    (h : from_proof.aborts key tag proof room n0 nonce domain clock ctx world = .NoAbort) :
    (from_proof key tag proof room n0 nonce domain clock ctx world).1 =
      { tag := tag, room := room, n0 := n0, nonce := nonce, domain := domain, role := key.role,
        seal_ := _root_.MoveOption.none SealContext } := by
  obtain ⟨c1, c2, hdom, _⟩ := from_proof_checks key tag proof room n0 nonce domain clock ctx world h
  have e1 : BoundedNat.lt tag RBig = true := by simp [lt_dec, r_val, c1]
  have e2 : BoundedNat.lt nonce RBig = true := by simp [lt_dec, r_val, c2]
  have e3 : (if BoundedNat.eq domain 1 = true then true
      else if BoundedNat.eq domain 2 = true then true else BoundedNat.eq domain 3) = true := by
    simp only [eq_dec, v8_1, v8_2, v8_3]
    rcases hdom with d | d | d <;> simp [d]
  unfold from_proof
  dsimp only
  rw [if_pos e1, if_pos e2, if_pos e3]

/-- M3 for `from_proof`. -/
theorem from_proof_minted (key : PassKey) (tag : BoundedNat (2^256)) (proof : List (BoundedNat (2^8)))
    (room : _root_.Object.ID) (n0 : _root_.MoveOption.MoveOption (BoundedNat (2^256))) (nonce : BoundedNat (2^256))
    (domain : BoundedNat (2^8)) (clock : _root_.Clock.Clock) (ctx : _root_.Tx_context.TxContext) (world : World)
    (h : from_proof.aborts key tag proof room n0 nonce domain clock ctx world = .NoAbort) :
    Minted (from_proof key tag proof room n0 nonce domain clock ctx world).1 := by
  obtain ⟨c1, c2, hdom, hn0, _, hrole, _⟩ := from_proof_checks key tag proof room n0 nonce domain clock ctx world h
  rw [from_proof_val key tag proof room n0 nonce domain clock ctx world h]
  refine ⟨hn0, ⟨fun hne => absurd rfl hne, fun d4 => ?_⟩, hrole, c1, c2⟩
  have d4' : domain.val = 4 := d4
  omega

/-- M2: a `from_proof_seal` that returns checked the field bounds, the seal context's `bind` is 32 bytes long,
and the proof verified under the key's current epoch and issuer key for the seal lane (circuit domain 1, the
seal's room and `bind`; membership.move:218, :316-318). -/
theorem from_proof_seal_checks (key : PassKey) (tag : BoundedNat (2^256)) (proof : List (BoundedNat (2^8)))
    (sc : SealContext) (nonce : BoundedNat (2^256)) (clock : _root_.Clock.Clock)
    (h : from_proof_seal.aborts key tag proof sc nonce clock = .NoAbort) :
    tag.val < R ∧ nonce.val < R ∧ (_root_.MoveVector.length (BoundedNat (2^8)) sc.bind).val = 32 ∧
      Verified key tag (context_of (BoundedNat.convert (1 : BoundedNat (2^8))) sc.room sc.bind) nonce proof
        clock := by
  unfold from_proof_seal.aborts at h
  dsimp only at h
  by_cases c1 : BoundedNat.lt tag RBig = true
  case neg => rw [if_neg c1] at h; cases h
  rw [if_pos c1] at h
  by_cases c2 : BoundedNat.lt nonce RBig = true
  case neg => rw [if_neg c2] at h; cases h
  rw [if_pos c2] at h
  simp only [lt_dec, r_val, decide_eq_true_eq] at c1 c2
  cases hl : seal_lane.aborts sc with
  | Aborted c => rw [hl] at h; cases h
  | NoAbort =>
    rw [hl] at h
    dsimp only at h
    cases hap : assert_proved.aborts key tag (seal_lane sc) nonce proof clock with
    | Aborted c => rw [hap] at h; cases h
    | NoAbort =>
      refine ⟨c1, c2, ?_, (assert_proved_verified _ _ _ _ _ _ hap).1⟩
      unfold seal_lane.aborts context_of.aborts at hl
      dsimp only at hl
      cases hr : halves.aborts (_root_.Object.id_to_bytes sc.room) with
      | Aborted c => rw [hr] at hl; cases hl
      | NoAbort =>
        rw [hr] at hl
        dsimp only at hl
        generalize halves (_root_.Object.id_to_bytes sc.room) = hz at hl
        obtain ⟨lo, hi⟩ := hz
        dsimp only at hl
        cases hbd : halves.aborts sc.bind with
        | Aborted c => rw [hbd] at hl; cases hl
        | NoAbort =>
          unfold halves.aborts at hbd
          dsimp only at hbd
          by_cases c3 : BoundedNat.eq (_root_.MoveVector.length (BoundedNat (2^8)) sc.bind) 32 = true
          · have := c3
            rw [eq_dec, v64_32] at this
            simpa using this
          · rw [if_neg c3] at hbd; cases hbd

/-- M2: the pass a returning `from_proof_seal` builds (membership.move:219-227). -/
theorem from_proof_seal_val (key : PassKey) (tag : BoundedNat (2^256)) (proof : List (BoundedNat (2^8)))
    (sc : SealContext) (nonce : BoundedNat (2^256)) (clock : _root_.Clock.Clock)
    (h : from_proof_seal.aborts key tag proof sc nonce clock = .NoAbort) :
    from_proof_seal key tag proof sc nonce clock =
      { tag := tag, room := sc.room, n0 := _root_.MoveOption.none (BoundedNat (2^256)), nonce := nonce,
        domain := 4, role := key.role, seal_ := _root_.MoveOption.some SealContext sc } := by
  obtain ⟨c1, c2, _⟩ := from_proof_seal_checks key tag proof sc nonce clock h
  have e1 : BoundedNat.lt tag RBig = true := by simp [lt_dec, r_val, c1]
  have e2 : BoundedNat.lt nonce RBig = true := by simp [lt_dec, r_val, c2]
  unfold from_proof_seal
  dsimp only
  rw [if_pos e1, if_pos e2]

/-- M3 for `from_proof_seal`. -/
theorem from_proof_seal_minted (key : PassKey) (tag : BoundedNat (2^256)) (proof : List (BoundedNat (2^8)))
    (sc : SealContext) (nonce : BoundedNat (2^256)) (clock : _root_.Clock.Clock)
    (h : from_proof_seal.aborts key tag proof sc nonce clock = .NoAbort) :
    Minted (from_proof_seal key tag proof sc nonce clock) := by
  obtain ⟨c1, c2, _⟩ := from_proof_seal_checks key tag proof sc nonce clock h
  rw [from_proof_seal_val key tag proof sc nonce clock h]
  refine ⟨⟨fun hne => absurd rfl hne, fun d => ?_⟩, ⟨fun _ => rfl, fun _ => ?_⟩, fun d => ?_, c1, c2⟩
  · have d' : (4 : BoundedNat (2^8)).val = 2 := d
    rw [v8_4] at d'
    omega
  · simp [_root_.MoveOption.some, _root_.MoveVector.singleton]
  · have d' : (4 : BoundedNat (2^8)).val = 3 := d
    rw [v8_4] at d'
    omega

end Proofs.MembershipMint
