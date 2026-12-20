
### `circuits/v4/membership/membership_v4.circom`

| Site | Check | Bits | Value ranged |
|---|---|---|---|
| `circuits/v4/membership/membership_v4.circom:125` | Num2Bits | 8 | `domain` |
| `circuits/v4/membership/membership_v4.circom:127` | Num2Bits | 8 | `zero` |
| `circuits/v4/membership/membership_v4.circom:129` | Num2Bits | 8 | `domainLimit` |
| `circuits/v4/membership/membership_v4.circom:148` | Num2Bits | 8 | `role` |
| `circuits/v4/membership/membership_v4.circom:150` | Num2Bits | 8 | `roleLimit` |
| `circuits/v4/membership/membership_v4.circom:157` | Num2Bits | 64 | `expiry` |
| `circuits/v4/membership/membership_v4.circom:159` | Num2Bits | 64 | `horizon_ms` |
| `circuits/v4/membership/membership_v4.circom:161` | Num2Bits | 64 | `epoch` |

| Site | Comparator | in[0] | ranged here | in[1] | ranged here |
|---|---|---|---|---|---|
| `circuits/v4/membership/membership_v4.circom:131` | LessThan(8) | `zero` | yes | `domain` | yes |
| `circuits/v4/membership/membership_v4.circom:135` | LessThan(8) | `domain` | yes | `domainLimit` | yes |
| `circuits/v4/membership/membership_v4.circom:152` | LessThan(8) | `role` | yes | `roleLimit` | yes |
| `circuits/v4/membership/membership_v4.circom:165` | LessThan(64) | `horizon_ms` | yes | `expiry` | yes |

### `circuits/v3/deposit/deposit.circom`

| Site | Check | Bits | Value ranged |
|---|---|---|---|
| `circuits/v3/deposit/deposit.circom:38` | Range | 64 | `value` |

### `circuits/v3/funds_read/funds_read.circom`

| Site | Check | Bits | Value ranged |
|---|---|---|---|
| `circuits/v3/funds_read/funds_read.circom:55` | Num2Bits | 64 | `fee_min` |

| Site | Comparator | in[0] | ranged here | in[1] | ranged here |
|---|---|---|---|---|---|
| `circuits/v3/funds_read/funds_read.circom:57` | LessEqThan(68) | `10 * fee_min` | see note | `amount` | see note |

### `circuits/v3/joinsplit/js4.circom`

| Site | Check | Bits | Value ranged |
|---|---|---|---|
| `circuits/v3/joinsplit/js4.circom:115` | Range | 64 | `relayer_fee` |

### `circuits/v4/joinsplit/js4c.circom`

| Site | Check | Bits | Value ranged |
|---|---|---|---|
| `circuits/v4/joinsplit/js4c.circom:203` | Range | 64 | `relayer_fee` |
| `circuits/v4/joinsplit/js4c.circom:227` | Range | 64 | `newWinStart_s` |
| `circuits/v4/joinsplit/js4c.circom:229` | Range | 64 | `newTotal` |

### `circuits/v4/loan_action/loan_action.circom`

| Site | Check | Bits | Value ranged |
|---|---|---|---|
| `circuits/v4/loan_action/loan_action.circom:283` | Range | 64 | `now_s` |
| `circuits/v4/loan_action/loan_action.circom:285` | Range | 64 | `gridStart_s` |
| `circuits/v4/loan_action/loan_action.circom:287` | Range | 64 | `close_s` |
| `circuits/v4/loan_action/loan_action.circom:289` | Range | 64 | `settle_by_s` |
| `circuits/v4/loan_action/loan_action.circom:291` | Range | 64 | `hb_expiry_s` |
| `circuits/v4/loan_action/loan_action.circom:293` | Range | 64 | `hb_at_s` |
| `circuits/v4/loan_action/loan_action.circom:295` | Range | 64 | `floor_price` |
| `circuits/v4/loan_action/loan_action.circom:297` | Num2Bits | 32 | `hb_gap_s` |
| `circuits/v4/loan_action/loan_action.circom:299` | Range | 64 | `pDown` |
| `circuits/v4/loan_action/loan_action.circom:301` | Range | 64 | `pUpSpot` |
| `circuits/v4/loan_action/loan_action.circom:303` | Range | 64 | `pUpEma` |
| `circuits/v4/loan_action/loan_action.circom:307` | Range | 64 | `floorPub[i]` |
| `circuits/v4/loan_action/loan_action.circom:310` | Range | 64 | `addAmt` |
| `circuits/v4/loan_action/loan_action.circom:312` | Bps10k | 14 | `ltv_bps` |
| `circuits/v4/loan_action/loan_action.circom:314` | Bps10k | 14 | `ltvNow` |
| `circuits/v4/loan_action/loan_action.circom:316` | Bps10k | 14 | `liq_bps` |
| `circuits/v4/loan_action/loan_action.circom:318` | Bps10k | 14 | `bonus_bps` |
| `circuits/v4/loan_action/loan_action.circom:320` | Bps10k | 14 | `keeper_liq_bps` |
| `circuits/v4/loan_action/loan_action.circom:322` | Bps10k | 14 | `keeper_default_bps` |
| `circuits/v4/loan_action/loan_action.circom:496` | Range | 64 | `maturityNew` |
| `circuits/v4/loan_action/loan_action.circom:686` | Num2Bits | 55 | `expQ` |
| `circuits/v4/loan_action/loan_action.circom:949` | Range | 64 | `nonceNew` |

| Site | Comparator | in[0] | ranged here | in[1] | ranged here |
|---|---|---|---|---|---|
| `circuits/v4/loan_action/loan_action.circom:561` | LessThan(64) | `now_s` | yes | `unlock_s` | see note |
| `circuits/v4/loan_action/loan_action.circom:885` | LessEqThan(64) | `close_s` | yes | `now_s` | yes |
| `circuits/v4/loan_action/loan_action.circom:888` | LessEqThan(64) | `now_s` | yes | `settle_by_s` | yes |
| `circuits/v4/loan_action/loan_action.circom:894` | LessThan(64) | `settle_by_s` | yes | `now_s` | yes |
| `circuits/v4/loan_action/loan_action.circom:902` | LessEqThan(65) | `now_s + hb_gap_s` | see note | `expiryNew` | see note |
| `circuits/v4/loan_action/loan_action.circom:905` | LessEqThan(65) | `expiryNew` | see note | `now_s + 86400` | see note |
| `circuits/v4/loan_action/loan_action.circom:908` | LessEqThan(65) | `hb_expiry_s` | yes | `expiryNew` | see note |
| `circuits/v4/loan_action/loan_action.circom:911` | LessEqThan(65) | `hb_at_s + hb_gap_s` | see note | `now_s` | yes |
| `circuits/v4/loan_action/loan_action.circom:918` | LessEqThan(64) | `hb_expiry_s` | yes | `now_s` | yes |
| `circuits/v4/loan_action/loan_action.circom:921` | LessThan(64) | `pUpSpot` | yes | `pUpEma` | yes |
| `circuits/v4/loan_action/loan_action.circom:925` | LessThan(64) | `low` | see note | `floor_price` | yes |
| `circuits/v4/loan_action/loan_action.circom:953` | LessThan(14) | `ltvNow` | yes | `ltv_bps` | yes |

### `circuits/v3/lib/divrem.circom`

| Site | Check | Bits | Value ranged |
|---|---|---|---|
| `circuits/v3/lib/divrem.circom:27` | Num2Bits | 64 | `q` |
| `circuits/v3/lib/divrem.circom:29` | Num2Bits | 64 | `r` |
| `circuits/v3/lib/divrem.circom:31` | Num2Bits | 64 | `den` |
| `circuits/v3/lib/divrem.circom:38` | Num2Bits | 80 | `q` |
| `circuits/v3/lib/divrem.circom:40` | Num2Bits | 80 | `r` |
| `circuits/v3/lib/divrem.circom:42` | Num2Bits | 80 | `den` |
| `circuits/v3/lib/divrem.circom:49` | Num2Bits | 96 | `q` |
| `circuits/v3/lib/divrem.circom:51` | Num2Bits | 96 | `r` |
| `circuits/v3/lib/divrem.circom:53` | Num2Bits | 96 | `den` |
| `circuits/v3/lib/divrem.circom:64` | Num2Bits | nb | `in` |

| Site | Comparator | in[0] | ranged here | in[1] | ranged here |
|---|---|---|---|---|---|
| `circuits/v3/lib/divrem.circom:33` | LessThan(64) | `r` | yes | `den` | yes |
| `circuits/v3/lib/divrem.circom:44` | LessThan(80) | `r` | yes | `den` | yes |
| `circuits/v3/lib/divrem.circom:55` | LessThan(96) | `r` | yes | `den` | yes |

### `circuits/v3/lib/fee_lane.circom`

| Site | Check | Bits | Value ranged |
|---|---|---|---|
| `circuits/v3/lib/fee_lane.circom:48` | Num2Bits | 64 | `base` |
| `circuits/v3/lib/fee_lane.circom:50` | Num2Bits | 64 | `fee_min` |
| `circuits/v3/lib/fee_lane.circom:52` | Num2Bits | 64 | `fee_max` |
| `circuits/v3/lib/fee_lane.circom:54` | Num2Bits | 14 | `fee_bps` |
| `circuits/v3/lib/fee_lane.circom:57` | Num2Bits | 14 | `bpsMax` |
| `circuits/v3/lib/fee_lane.circom:71` | Num2Bits | 64 | `q` |
| `circuits/v3/lib/fee_lane.circom:77` | Num2Bits | 64 | `cap` |
| `circuits/v3/lib/fee_lane.circom:84` | Num2Bits | 64 | `lo` |
| `circuits/v3/lib/fee_lane.circom:105` | Num2Bits | 64 | `fee` |
| `circuits/v3/lib/fee_lane.circom:110` | Num2Bits | 78 | `feeScaled` |
| `circuits/v3/lib/fee_lane.circom:112` | Num2Bits | 78 | `rateCap` |

| Site | Comparator | in[0] | ranged here | in[1] | ranged here |
|---|---|---|---|---|---|
| `circuits/v3/lib/fee_lane.circom:59` | LessEqThan(14) | `fee_bps` | yes | `bpsMax` | yes |
| `circuits/v3/lib/fee_lane.circom:73` | LessThan(64) | `fee_max` | yes | `base` | yes |
| `circuits/v3/lib/fee_lane.circom:80` | LessThan(64) | `fee_min` | yes | `cap` | yes |
| `circuits/v3/lib/fee_lane.circom:87` | LessThan(64) | `q` | yes | `lo` | yes |
| `circuits/v3/lib/fee_lane.circom:90` | LessThan(64) | `cap` | yes | `q` | yes |
| `circuits/v3/lib/fee_lane.circom:114` | LessEqThan(78) | `feeScaled` | yes | `rateCap` | yes |

### `circuits/v3/lib/fee_flat.circom`

| Site | Check | Bits | Value ranged |
|---|---|---|---|
| `circuits/v3/lib/fee_flat.circom:42` | Num2Bits | 64 | `base` |
| `circuits/v3/lib/fee_flat.circom:44` | Num2Bits | 64 | `fee_min` |
| `circuits/v3/lib/fee_flat.circom:46` | Num2Bits | 64 | `fee_max` |
| `circuits/v3/lib/fee_flat.circom:48` | Num2Bits | 14 | `fee_bps` |
| `circuits/v3/lib/fee_flat.circom:51` | Num2Bits | 14 | `bpsMax` |
| `circuits/v3/lib/fee_flat.circom:66` | Num2Bits | 78 | `feeScaled` |
| `circuits/v3/lib/fee_flat.circom:68` | Num2Bits | 78 | `rateCap` |

| Site | Comparator | in[0] | ranged here | in[1] | ranged here |
|---|---|---|---|---|---|
| `circuits/v3/lib/fee_flat.circom:53` | LessEqThan(14) | `fee_bps` | yes | `bpsMax` | yes |
| `circuits/v3/lib/fee_flat.circom:70` | LessEqThan(78) | `feeScaled` | yes | `rateCap` | yes |

### `circuits/v3/lib/interest.circom`

| Site | Check | Bits | Value ranged |
|---|---|---|---|
| `circuits/v3/lib/interest.circom:32` | Num2Bits | 64 | `principal` |
| `circuits/v3/lib/interest.circom:35` | Num2Bits | 14 | `rate_bps` |
| `circuits/v3/lib/interest.circom:38` | Num2Bits | 14 | `rateMax` |
| `circuits/v3/lib/interest.circom:45` | Num2Bits | 64 | `term_ms` |
| `circuits/v3/lib/interest.circom:48` | Num2Bits | 64 | `termMax` |
| `circuits/v3/lib/interest.circom:56` | Num2Bits | 64 | `den1` |
| `circuits/v3/lib/interest.circom:58` | Num2Bits | 64 | `q_term` |
| `circuits/v3/lib/interest.circom:60` | Num2Bits | 64 | `r_term` |
| `circuits/v3/lib/interest.circom:62` | Num2Bits | 23 | `q_term` |
| `circuits/v3/lib/interest.circom:77` | Num2Bits | 96 | `den2` |
| `circuits/v3/lib/interest.circom:79` | Num2Bits | 96 | `q_intr` |
| `circuits/v3/lib/interest.circom:81` | Num2Bits | 96 | `r_intr` |
| `circuits/v3/lib/interest.circom:91` | Num2Bits | 64 | `owed` |

| Site | Comparator | in[0] | ranged here | in[1] | ranged here |
|---|---|---|---|---|---|
| `circuits/v3/lib/interest.circom:40` | LessEqThan(14) | `rate_bps` | yes | `rateMax` | yes |
| `circuits/v3/lib/interest.circom:50` | LessEqThan(64) | `term_ms` | yes | `termMax` | yes |

### `circuits/v3/lib/note.circom`

| Site | Check | Bits | Value ranged |
|---|---|---|---|
| `circuits/v3/lib/note.circom:15` | U64 | 64 | `amount` |

### `circuits/v3/lib/range.circom`

| Site | Check | Bits | Value ranged |
|---|---|---|---|
| `circuits/v3/lib/range.circom:15` | Range | 64 | `in` |
| `circuits/v3/lib/range.circom:23` | Num2Bits | 14 | `in` |
| `circuits/v3/lib/range.circom:26` | Num2Bits | 14 | `cap` |
| `circuits/v3/lib/range.circom:41` | Range | nb | `diff` |

| Site | Comparator | in[0] | ranged here | in[1] | ranged here |
|---|---|---|---|---|---|
| `circuits/v3/lib/range.circom:28` | LessEqThan(14) | `in` | yes | `cap` | yes |

### `circuits/v3/lib/value.circom`

| Site | Check | Bits | Value ranged |
|---|---|---|---|
| `circuits/v3/lib/value.circom:55` | Num2Bits | 5 | `c_dec` |
| `circuits/v3/lib/value.circom:57` | Num2Bits | 5 | `l_dec` |
| `circuits/v3/lib/value.circom:59` | Num2Bits | 5 | `expo` |
| `circuits/v3/lib/value.circom:62` | Num2Bits | 5 | `decMax` |
| `circuits/v3/lib/value.circom:78` | Num2Bits | 6 | `cPlus` |
| `circuits/v3/lib/value.circom:81` | Num2Bits | 6 | `sumMax` |
| `circuits/v3/lib/value.circom:87` | Num2Bits | 6 | `l_dec` |
| `circuits/v3/lib/value.circom:99` | Num2Bits | 64 | `amount` |
| `circuits/v3/lib/value.circom:101` | Num2Bits | 64 | `price` |
| `circuits/v3/lib/value.circom:106` | Num2Bits | 188 | `q` |
| `circuits/v3/lib/value.circom:109` | Num2Bits | 128 | `qDown` |
| `circuits/v3/lib/value.circom:113` | Num2Bits | 60 | `denUp` |
| `circuits/v3/lib/value.circom:116` | Num2Bits | 120 | `r` |
| `circuits/v3/lib/value.circom:118` | Num2Bits | 120 | `powD.out` |
| `circuits/v3/lib/value.circom:146` | Num2Bits | 5 | `c_dec` |
| `circuits/v3/lib/value.circom:148` | Num2Bits | 5 | `l_dec` |
| `circuits/v3/lib/value.circom:150` | Num2Bits | 5 | `expo` |
| `circuits/v3/lib/value.circom:153` | Num2Bits | 5 | `decMax` |
| `circuits/v3/lib/value.circom:169` | Num2Bits | 6 | `cPlus` |
| `circuits/v3/lib/value.circom:172` | Num2Bits | 6 | `sumMax` |
| `circuits/v3/lib/value.circom:178` | Num2Bits | 6 | `l_dec` |
| `circuits/v3/lib/value.circom:186` | Num2Bits | 6 | `upShift` |
| `circuits/v3/lib/value.circom:188` | Num2Bits | 6 | `downShift` |
| `circuits/v3/lib/value.circom:196` | Num2Bits | 64 | `value` |
| `circuits/v3/lib/value.circom:198` | Num2Bits | 64 | `price` |
| `circuits/v3/lib/value.circom:201` | Num2Bits | 184 | `q` |
| `circuits/v3/lib/value.circom:204` | Num2Bits | 64 | `qDown` |
| `circuits/v3/lib/value.circom:209` | Num2Bits | 124 | `r` |
| `circuits/v3/lib/value.circom:211` | Num2Bits | 124 | `den` |
| `circuits/v3/lib/value.circom:231` | Num2Bits | 188 | `v` |
| `circuits/v3/lib/value.circom:233` | Num2Bits | 64 | `owed` |
| `circuits/v3/lib/value.circom:235` | Num2Bits | 14 | `liq_bps` |
| `circuits/v3/lib/value.circom:238` | Num2Bits | 14 | `bpsMax` |
| `circuits/v3/lib/value.circom:247` | Num2Bits | 202 | `left` |
| `circuits/v3/lib/value.circom:249` | Num2Bits | 202 | `right` |
| `circuits/v3/lib/value.circom:265` | Num2Bits | 184 | `a` |
| `circuits/v3/lib/value.circom:267` | Num2Bits | 184 | `b` |

| Site | Comparator | in[0] | ranged here | in[1] | ranged here |
|---|---|---|---|---|---|
| `circuits/v3/lib/value.circom:64` | LessEqThan(5) | `c_dec` | yes | `decMax` | yes |
| `circuits/v3/lib/value.circom:68` | LessEqThan(5) | `l_dec` | yes | `decMax` | yes |
| `circuits/v3/lib/value.circom:72` | LessEqThan(5) | `expo` | yes | `decMax` | yes |
| `circuits/v3/lib/value.circom:83` | LessEqThan(6) | `cPlus` | yes | `sumMax` | yes |
| `circuits/v3/lib/value.circom:90` | LessEqThan(6) | `cPlus` | yes | `l_dec` | yes |
| `circuits/v3/lib/value.circom:120` | LessThan(120) | `r` | yes | `powD.out` | yes |
| `circuits/v3/lib/value.circom:155` | LessEqThan(5) | `c_dec` | yes | `decMax` | yes |
| `circuits/v3/lib/value.circom:159` | LessEqThan(5) | `l_dec` | yes | `decMax` | yes |
| `circuits/v3/lib/value.circom:163` | LessEqThan(5) | `expo` | yes | `decMax` | yes |
| `circuits/v3/lib/value.circom:174` | LessEqThan(6) | `cPlus` | yes | `sumMax` | yes |
| `circuits/v3/lib/value.circom:181` | LessEqThan(6) | `l_dec` | yes | `cPlus` | yes |
| `circuits/v3/lib/value.circom:213` | LessThan(124) | `r` | yes | `den` | yes |
| `circuits/v3/lib/value.circom:240` | LessEqThan(14) | `liq_bps` | yes | `bpsMax` | yes |
| `circuits/v3/lib/value.circom:251` | GreaterThan(202) | `left` | yes | `right` | yes |
| `circuits/v3/lib/value.circom:269` | LessThan(184) | `a` | yes | `b` | yes |

### `circuits/v3/lib/ecdh_blind.circom`

| Site | Check | Bits | Value ranged |
|---|---|---|---|
| `circuits/v3/lib/ecdh_blind.circom:78` | Num2Bits | 253 | `e` |

### `circuits/v4/lib/cap.circom`

| Site | Check | Bits | Value ranged |
|---|---|---|---|
| `circuits/v4/lib/cap.circom:52` | U64 | 64 | `capAct` |
| `circuits/v4/lib/cap.circom:54` | U64 | 64 | `capWin` |
| `circuits/v4/lib/cap.circom:56` | Range | 32 | `winLen_s` |
| `circuits/v4/lib/cap.circom:58` | U64 | 64 | `expiry_s` |
| `circuits/v4/lib/cap.circom:135` | U64 | 64 | `winStart_s` |
| `circuits/v4/lib/cap.circom:137` | U64 | 64 | `total` |
| `circuits/v4/lib/cap.circom:139` | U64 | 64 | `now_s` |
| `circuits/v4/lib/cap.circom:141` | U64 | 64 | `spend` |

| Site | Comparator | in[0] | ranged here | in[1] | ranged here |
|---|---|---|---|---|---|
| `circuits/v4/lib/cap.circom:144` | LessEqThan(64) | `winStart_s` | yes | `now_s` | yes |
| `circuits/v4/lib/cap.circom:148` | LessEqThan(65) | `winStart_s + winLen_s` | see note | `now_s` | yes |
| `circuits/v4/lib/cap.circom:157` | LessEqThan(64) | `spend` | yes | `capAct` | see note |
| `circuits/v4/lib/cap.circom:161` | LessEqThan(65) | `totalNext` | see note | `capWin` | see note |
| `circuits/v4/lib/cap.circom:165` | LessEqThan(65) | `now_s + 120` | see note | `expiry_s` | see note |

### `circuits/v4/lib/health_parts.circom`

| Site | Check | Bits | Value ranged |
|---|---|---|---|
| `circuits/v4/lib/health_parts.circom:28` | Num2Bits | 14 | `in` |
| `circuits/v4/lib/health_parts.circom:31` | Num2Bits | 14 | `cap` |
| `circuits/v4/lib/health_parts.circom:60` | Num2Bits | 64 | `time_s` |
| `circuits/v4/lib/health_parts.circom:62` | Num2Bits | 64 | `maturity_s` |
| `circuits/v4/lib/health_parts.circom:65` | Num2Bits | 65 | `deadline` |
| `circuits/v4/lib/health_parts.circom:67` | Num2Bits | 65 | `time_s` |
| `circuits/v4/lib/health_parts.circom:83` | Num2Bits | 14 | `a` |
| `circuits/v4/lib/health_parts.circom:85` | Num2Bits | 14 | `b` |
| `circuits/v4/lib/health_parts.circom:88` | Num2Bits | 15 | `sum` |
| `circuits/v4/lib/health_parts.circom:90` | Num2Bits | 15 | `cap` |

| Site | Comparator | in[0] | ranged here | in[1] | ranged here |
|---|---|---|---|---|---|
| `circuits/v4/lib/health_parts.circom:33` | LessEqThan(14) | `in` | yes | `cap` | yes |
| `circuits/v4/lib/health_parts.circom:70` | LessThan(65) | `time_s` | yes | `deadline` | yes |
| `circuits/v4/lib/health_parts.circom:92` | LessEqThan(15) | `sum` | yes | `cap` | yes |

### `circuits/v4/lib/lock_v4.circom`

| Site | Check | Bits | Value ranged |
|---|---|---|---|
| `circuits/v4/lib/lock_v4.circom:22` | U64 | 64 | `amount` |
| `circuits/v4/lib/lock_v4.circom:24` | U64 | 64 | `unlock_s` |
| `circuits/v4/lib/lock_v4.circom:60` | U64 | 64 | `collAmt` |
