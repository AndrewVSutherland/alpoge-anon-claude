module
public import P.DiophantineApplications.SuperellipticHeights.ExistsComputable
public import P.DiophantineApplications.SuperellipticHeights.Primrec
public import P.DiophantineApplications.SuperellipticHeights.ComputableToComp
public import P.DiophantineApplications.SuperellipticHeights.Range
public import P.DiophantineApplications.SuperellipticHeights.Range4
public import P.DiophantineApplications.SuperellipticHeights.Range5
public import P.DiophantineApplications.SuperellipticHeights.Primrec2
public import P.DiophantineApplications.SuperellipticHeights.LtMaxOfLtRight
public import P.DiophantineApplications.SuperellipticHeights.NatDegreeMapEqOfInjective
public import P.DiophantineApplications.SuperellipticHeights.Range2
public import P.DiophantineApplications.SuperellipticHeights.MulNeZeroLinearCombination
public import P.DiophantineApplications.SuperellipticHeights.SubNeZeroDivNeZero
public import P.DiophantineApplications.SuperellipticHeights.MulNeZeroPowNeZero

@[expose] public section

namespace NatMulToCompTheory

open AbcStatement Corollaries Polynomial

def computableInProof_16 (A : ℕ → ℕ → ℕ) (d : ℕ) : ℕ := A d 0 + 5

def computableInProof_20 (A : ℕ → ℕ → ℕ) (d : ℕ) : ℕ := 20 * A d 3 + 100

def computableInProof_17 (A : ℕ → ℕ → ℕ) (d : ℕ) : ℕ := 1000 * A d 49 + 5000

def rangeInProof_44 (A : ℕ → ℕ → ℕ) (d k : ℕ) : ℕ :=
  rangeInProof_70 (stepInProof_11 (primrecInProof_25 (computableInProof_16 A))) d k

def rangeComputable (A : ℕ → ℕ → ℕ) (d k : ℕ) : ℕ :=
  rangeInProof_80 (computableInProof_20 A) d k

def rangeInProof_25 (A : ℕ → ℕ → ℕ) : ℕ := primrecInProof_24 (rangeInProof_44 A 1 3)

def rangeInProof_53 (A : ℕ → ℕ → ℕ) (n : ℕ) : ℕ := ltMaxOfLtRight (fun n => rangeInProof_39 A 1 n 0) n

def rangeInProof_54 (A : ℕ → ℕ → ℕ) (n : ℕ) : ℕ :=
  natDegreeMapEqOfInjective (fun n => rangeInProof_39 A 1 n 0) n

def rangeInProof_58 (A : ℕ → ℕ → ℕ) (k H : ℕ) : ℕ :=
  rangeInProof_69 (computableInProof_20 A) k H

private theorem relativeInequalityAt_30 {A : ℕ → ℕ → ℕ} (hA : NumberFieldFinrankCondition_22 A) (d n : ℕ) {ε : ℝ}
    (h : 1 / ((n : ℝ) + 1) = ε) : RelativeInequalityAt d ε (A d n) :=
  h ▸ hA d n

theorem addGt_157 {a : ℕ → ℕ} (ha : ∀ d, RelativeInequalityAt d 1 (a d)) : MaxCondition_19 (fun d => a d + 5) := by
  intro d
  have h := mulNeZeroLinearCombination d (a d) (ha d)
  rw [Nat.abs_cast] at h
  push_cast
  exact h

theorem addGt_133 {a : ℕ → ℕ} (ha : ∀ d, RelativeInequalityAt d (1 / 4) (a d)) :
    MaxCondition_8 (fun d => 20 * a d + 100) := by
  intro d
  have h := subNeZeroDivNeZero_2 d (a d) (ha d)
  rw [Nat.abs_cast] at h
  push_cast
  exact h

theorem addGt_152 {a : ℕ → ℕ} (ha : ∀ d, RelativeInequalityAt d (1 / 50) (a d)) :
    MaxCondition_25 (fun d => 1000 * a d + 5000) := by
  intro d
  have h := mulNeZeroPowNeZero_2 d (a d) (ha d)
  rw [Nat.abs_cast] at h
  push_cast
  exact h

variable {A : ℕ → ℕ → ℕ}

theorem addGt_80 (hA : NumberFieldFinrankCondition_22 A) : MaxCondition_19 (computableInProof_16 A) :=
  addGt_157 (a := fun d => A d 0) fun d => relativeInequalityAt_30 hA d 0 (by norm_num)

theorem addGt_63 (hA : NumberFieldFinrankCondition_22 A) : MaxCondition_8 (computableInProof_20 A) :=
  addGt_133 (a := fun d => A d 3) fun d => relativeInequalityAt_30 hA d 3 (by norm_num)

theorem addGt_77 (hA : NumberFieldFinrankCondition_22 A) : MaxCondition_25 (computableInProof_17 A) :=
  addGt_152 (a := fun d => A d 49) fun d => relativeInequalityAt_30 hA d 49 (by norm_num)

theorem rangeInProof_49 (hA : NumberFieldFinrankCondition_22 A) :
    MaxCondition_13 (rangeInProof_44 A) :=
  rangeInProof_75
    (stepInProof_14 (castAddCastMul (addGt_80 hA)))

theorem addGt_102 (hA : NumberFieldFinrankCondition_22 A) :
    MaxCondition_16 (rangeComputable A) :=
  rangeInProof_90 (addGt_63 hA)

theorem rangeInProof_41 (hA : NumberFieldFinrankCondition_22 A) : MaxCondition_3 (rangeInProof_25 A) :=
  castRingHomHfdef (rangeInProof_49 hA 1 3 le_rfl)

theorem maxConditionRange_2 (hA : NumberFieldFinrankCondition_22 A) :
    MaxCondition_17 (rangeInProof_39 A) := rangeInProof_60 hA

private theorem rangeInProof_104 (hA : NumberFieldFinrankCondition_22 A) (n : ℕ) (hn : 3 ≤ n) :
    NumberFieldFinrankCondition_92 1 n 1 (rangeInProof_39 A 1 n 0) :=
  rangeInProof_60 hA 1 n 0 1 hn (by norm_num)

theorem rangeInProof_78 (hA : NumberFieldFinrankCondition_22 A) : CastRingHomCoeffCondition (rangeInProof_53 A) :=
  hfdegHroots (c := fun n => rangeInProof_39 A 1 n 0) (rangeInProof_104 hA)

theorem maxConditionRange (hA : NumberFieldFinrankCondition_22 A) : MaxCondition_12 (rangeInProof_54 A) :=
  hcastAbsOfNonneg (c := fun n => rangeInProof_39 A 1 n 0) (rangeInProof_104 hA)

theorem rangeInProof_71 (hA : NumberFieldFinrankCondition_22 A) :
    MaxCondition_7 (rangeInProof_58 A) :=
  rangeInProof_77 (addGt_63 hA)

private theorem computableGt_194 (hA : Computable₂ A) (n : ℕ) : Computable fun d => A d n :=
  hA.comp Computable.id (Computable.const n)

theorem computableInProof_116 (hA : Computable₂ A) : Computable (computableInProof_16 A) :=
  Primrec.nat_add.to_comp.comp (computableGt_194 hA 0) (Computable.const 5)

theorem computableInProof_107 (hA : Computable₂ A) : Computable (computableInProof_20 A) :=
  Primrec.nat_add.to_comp.comp
    (Primrec.nat_mul.to_comp.comp (Computable.const 20) (computableGt_194 hA 3)) (Computable.const 100)

theorem computableInProof_79 (hA : Computable₂ A) : Computable (computableInProof_17 A) :=
  Primrec.nat_add.to_comp.comp
    (Primrec.nat_mul.to_comp.comp (Computable.const 1000) (computableGt_194 hA 49))
    (Computable.const 5000)

theorem computableRange_7 (hA : Computable₂ A) :
    Computable₂ (rangeInProof_44 A) :=
  computableRange_5
    (computableStep (computableInProof_23 (computableInProof_116 hA)))

theorem computableInProof_99 (hA : Computable₂ A) :
    Computable₂ (rangeComputable A) :=
  computableRange_4 (computableInProof_107 hA)

theorem computableGt_215 (hA : Computable₂ A) :
    Computable fun n => rangeInProof_39 A 1 n 0 := by
  have h : Computable fun n : ℕ => (fun p : ℕ × ℕ × ℕ => rangeInProof_39 A p.1 p.2.1 p.2.2)
      ((1 : ℕ), n, (0 : ℕ)) :=
    (computableGtRange_10 hA).comp
      ((Computable.const (1 : ℕ)).pair (Computable.id.pair (Computable.const (0 : ℕ))))
  exact h

theorem computableInProof_83 (hA : Computable₂ A) : Computable (rangeInProof_53 A) :=
  computableInProof_26 (computableGt_215 hA)

theorem computableInProof_64 (hA : Computable₂ A) : Computable (rangeInProof_54 A) :=
  computableInProof_47 (computableGt_215 hA)

theorem computableRange_8 (hA : Computable₂ A) :
    Computable₂ (rangeInProof_58 A) :=
  computableRange (computableInProof_107 hA)

theorem addGt_181 : RelativeInequalityAllDegreesAt_2 := fun h d => by
  obtain ⟨a, ha⟩ := existsRelativeInequalityAt_5 h
  exact ⟨_, addGt_157 ha d⟩

theorem addGtRange : UniformSuperellipticCondition := fun hU => by
  obtain ⟨A, hA⟩ := existsRelativeInequalityAllDegreesAt hU
  exact ⟨fun d k hk => ⟨_, addGt_102 hA d k hk⟩,
    fun d k hk => ⟨_, rangeInProof_49 hA d k hk⟩⟩

theorem uniformCondition_12 : UniformCondition_11 := fun hU => by
  obtain ⟨A, hA⟩ := existsRelativeInequalityAllDegreesAt hU
  exact ⟨_, rangeInProof_41 hA⟩

theorem uniformCondition_20 : UniformCondition_7 := fun hU d n ε hn hε => by
  obtain ⟨A, hA⟩ := existsRelativeInequalityAllDegreesAt hU
  refine ⟨_, rangeInProof_60 hA d n ⌈1 / ε⌉₊ ε hn ?_⟩
  have hN : 1 / ε ≤ (⌈1 / ε⌉₊ : ℝ) := Nat.le_ceil _
  have h1 : 1 ≤ ε * (⌈1 / ε⌉₊ : ℝ) := by
    calc (1 : ℝ) = ε * (1 / ε) := by field_simp
      _ ≤ ε * (⌈1 / ε⌉₊ : ℝ) := mul_le_mul_of_nonneg_left hN hε.le
  rw [div_le_iff₀ (by positivity)]
  nlinarith

theorem uniformCondition_23 : UniformCondition_2 := fun hU n hn => by
  obtain ⟨A, hA⟩ := existsRelativeInequalityAllDegreesAt hU
  exact ⟨_, rangeInProof_78 hA n hn⟩

theorem uniformCondition_17 : UniformCondition_9 := fun hU n hn => by
  obtain ⟨A, hA⟩ := existsRelativeInequalityAllDegreesAt hU
  exact ⟨_, maxConditionRange hA n hn⟩

theorem uniformCondition_16 : UniformCondition_10 := fun hU => by
  obtain ⟨A, hA⟩ := existsRelativeInequalityAllDegreesAt hU
  exact natDegreeRange (rangeInProof_71 hA)

theorem addGt_127 : RelativeInequalityAllDegreesAt_3 := fun h d => by
  obtain ⟨a, ha⟩ := existsRelativeInequalityAt_5 h
  exact ⟨_, addGt_152 ha d⟩

end NatMulToCompTheory
