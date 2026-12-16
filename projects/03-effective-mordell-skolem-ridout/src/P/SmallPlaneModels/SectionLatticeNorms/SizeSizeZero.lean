module
public import P.SmallPlaneModels.ChartEquations.FinsuppEqAdd
public import P.SmallPlaneModels.SectionLatticeNorms.NatDegreeMonomialLeAsSumRange

@[expose] public section

noncomputable section

namespace Arithmetic.CurveReduction
open Arithmetic.V.EffectiveForm NumberField AbcStatement Polynomial
open scoped Polynomial.Bivariate

section Point
variable {F : Type} [Field F] [NumberField F] {J : ℝ}

def maxInProof_16 (J : ℝ) (x : F) : ℕ := ⌈ht x / max 1 J⌉₊

omit [NumberField F] in
private theorem maxStrictBound_5 (J : ℝ) : (0 : ℝ) < max 1 J := lt_of_lt_of_le one_pos (le_max_left _ _)

omit [NumberField F] in
private theorem logLeMax_7 (J : ℝ) : Real.log 2 ≤ max 1 J := by
  have h := Real.log_le_sub_one_of_pos (x := 2) (by norm_num)
  linarith [le_max_left 1 J]

theorem maxIff_4 {x : F} {n : ℕ} : maxInProof_16 J x ≤ n ↔ ht x ≤ n * max 1 J := by
  rw [maxInProof_16, Nat.ceil_le, div_le_iff₀ (maxStrictBound_5 J)]

theorem maxBound_117 (x y : F) : maxInProof_16 J (x * y) ≤ maxInProof_16 J x + maxInProof_16 J y := by
  rw [maxIff_4]
  have hx := (maxIff_4 (J := J) (x := x)).mp le_rfl
  have hy := (maxIff_4 (J := J) (x := y)).mp le_rfl
  push_cast
  linarith [mulLeAdd_2 x y]

theorem maxBound_213 (x y : F) : maxInProof_16 J (x + y) ≤ maxInProof_16 J x + maxInProof_16 J y + 1 := by
  rw [maxIff_4]
  have hx := (maxIff_4 (J := J) (x := x)).mp le_rfl
  have hy := (maxIff_4 (J := J) (x := y)).mp le_rfl
  push_cast
  linarith [addLeLog_2 x y, logLeMax_7 J]

variable (F J) in
def sizeMax : ProjectiveVarietiesCondition_2 F where
  size := maxInProof_16 J
  size_zero := by simp [maxInProof_16]
  size_one := by simp [maxInProof_16]
  sizeIdentity_2 x := by simp [maxInProof_16]
  sizeIdentity := maxBound_117
  sizeLeMax := maxBound_213

theorem sizeMaxIffMax {x : F} {n : ℕ} : (sizeMax F J).size x ≤ n ↔ ht x ≤ n * max 1 J := maxIff_4

@[simp] theorem sizeMaxIdentity (x : F) : (sizeMax F J).size x⁻¹ = (sizeMax F J).size x := by
  simp only [sizeMax, maxInProof_16, unfoldLogHeightEq]

theorem sizeMaxBound (x y : F) :
    (sizeMax F J).size (x / y) ≤ (sizeMax F J).size x + (sizeMax F J).size y := by
  rw [div_eq_mul_inv]
  exact ((sizeMax F J).sizeIdentity x y⁻¹).trans (by rw [sizeMaxIdentity])

theorem sizeMaxLeJ (j : ℕ) : (sizeMax F J).size (algebraMap ℚ F (j : ℚ)⁻¹) ≤ j := by
  rw [map_inv₀, map_natCast, sizeMaxIdentity]
  exact (sizeMax F J).sizeLeN_2 j

theorem sizeMaxLeN {N n : ℕ} (h : Real.log N ≤ n * max 1 J) : (sizeMax F J).size (N : F) ≤ n := by
  rw [sizeMaxIffMax]
  exact (logBound_10 N).trans h

end Point

variable {Ω : Type*} {F : Ω → Type} [∀ o, Field (F o)] [∀ o, NumberField (F o)] {H : Ω → ℝ}

def arithmeticFixedDegree_8 (x : subringInProof_31 F H) : ℕ := sInf {n : ℕ | ∀ o, ht (x.1 o) ≤ n * max 1 (H o)}

private theorem logBound_43 {x : subringInProof_31 F H} {m n : ℕ} (hmn : m ≤ n)
    (hm : ∀ o, ht (x.1 o) ≤ m * max 1 (H o)) : ∀ o, ht (x.1 o) ≤ n * max 1 (H o) := fun o =>
  (hm o).trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hmn) (maxStrictBound_5 (H o)).le)

private theorem maxBound_210 (x : subringInProof_31 F H) :
    {n : ℕ | ∀ o, ht (x.1 o) ≤ n * max 1 (H o)}.Nonempty := by
  obtain ⟨C, hC⟩ := subringInProof_31.ringHomIffBind.mp x.2
  exact ⟨⌈C⌉₊, fun o => (hC o).trans (mul_le_mul_of_nonneg_right (Nat.le_ceil C) (maxStrictBound_5 (H o)).le)⟩

theorem maxIff_3 {x : subringInProof_31 F H} {n : ℕ} :
    arithmeticFixedDegree_8 x ≤ n ↔ ∀ o, ht (x.1 o) ≤ n * max 1 (H o) :=
  ⟨fun h => logBound_43 h (Nat.sInf_mem (maxBound_210 x)), fun h => Nat.sInf_le h⟩

theorem valueEqZero_1075 : arithmeticFixedDegree_8 (0 : subringInProof_31 F H) = 0 :=
  Nat.le_zero.mp (maxIff_3.mpr fun o => by simp)

theorem valueEqZero_1245 : arithmeticFixedDegree_8 (1 : subringInProof_31 F H) = 0 :=
  Nat.le_zero.mp (maxIff_3.mpr fun o => by simp)

theorem leAntisymmMaxIffEq (x : subringInProof_31 F H) : arithmeticFixedDegree_8 (-x) = arithmeticFixedDegree_8 x := by
  refine le_antisymm (maxIff_3.mpr fun o => ?_) (maxIff_3.mpr fun o => ?_)
  · simpa using maxIff_3.mp (le_refl (arithmeticFixedDegree_8 x)) o
  · simpa using maxIff_3.mp (le_refl (arithmeticFixedDegree_8 (-x))) o

theorem mulLeAdd_68 (x y : subringInProof_31 F H) : arithmeticFixedDegree_8 (x * y) ≤ arithmeticFixedDegree_8 x + arithmeticFixedDegree_8 y := by
  refine maxIff_3.mpr fun o => ?_
  have hx := maxIff_3.mp (le_refl (arithmeticFixedDegree_8 x)) o
  have hy := maxIff_3.mp (le_refl (arithmeticFixedDegree_8 y)) o
  have h := mulLeAdd_2 (x.1 o) (y.1 o)
  show ht (x.1 o * y.1 o) ≤ ((arithmeticFixedDegree_8 x + arithmeticFixedDegree_8 y : ℕ) : ℝ) * max 1 (H o)
  push_cast
  linarith

theorem addBound_495 (x y : subringInProof_31 F H) : arithmeticFixedDegree_8 (x + y) ≤ arithmeticFixedDegree_8 x + arithmeticFixedDegree_8 y + 1 := by
  refine maxIff_3.mpr fun o => ?_
  have hx := maxIff_3.mp (le_refl (arithmeticFixedDegree_8 x)) o
  have hy := maxIff_3.mp (le_refl (arithmeticFixedDegree_8 y)) o
  have h := addLeLog_2 (x.1 o) (y.1 o)
  have h2 := logLeMax_7 (H o)
  show ht (x.1 o + y.1 o) ≤ ((arithmeticFixedDegree_8 x + arithmeticFixedDegree_8 y + 1 : ℕ) : ℝ) * max 1 (H o)
  push_cast
  linarith

variable (F H) in
def sizeSizeZero_2 : ProjectiveVarietiesCondition_2 (subringInProof_31 F H) where
  size := arithmeticFixedDegree_8
  size_zero := valueEqZero_1075
  size_one := valueEqZero_1245
  sizeIdentity_2 := leAntisymmMaxIffEq
  sizeIdentity := mulLeAdd_68
  sizeLeMax := addBound_495

namespace sizeSizeZero_2

theorem valuationIffComap {x : subringInProof_31 F H} {n : ℕ} :
    (sizeSizeZero_2 F H).size x ≤ n ↔ ∀ o, ht (x.1 o) ≤ n * max 1 (H o) := maxIff_3

theorem sizeIffSizeMax {x : subringInProof_31 F H} {n : ℕ} :
    (sizeSizeZero_2 F H).size x ≤ n ↔ ∀ o, (sizeMax (F o) (H o)).size (x.1 o) ≤ n := by
  rw [valuationIffComap]
  exact forall_congr' fun o => sizeMaxIffMax.symm

private theorem natDegreeLeD_13 {R : Type*} [CommRing R] {S : Ω → Type*} [∀ o, CommRing (S o)]
    (f : ∀ o, R →+* S o) (hf : ∀ r, (∀ o, f o r = 0) → r = 0) {p : R[X]} {d : ℕ}
    (hp : ∀ o, (p.map (f o)).natDegree ≤ d) : p.natDegree ≤ d := by
  rw [natDegree_le_iff_coeff_eq_zero]
  intro N hN
  refine hf _ fun o => ?_
  rw [← coeff_map]
  exact coeff_eq_zero_of_natDegree_lt ((hp o).trans_lt hN)

private theorem valueEqZero_378 {r : subringInProof_31 F H} (hr : ∀ o, subringInProof_31.valueImpl o r = 0) : r = 0 :=
  Subtype.ext (funext fun o => by simpa using hr o)

private theorem qEqZero_18 {q : (subringInProof_31 F H)[X]}
    (hq : ∀ o, q.map (subringInProof_31.valueImpl o) = 0) : q = 0 := by
  refine Polynomial.ext fun k => ?_
  rw [coeff_zero]
  refine valueEqZero_378 (F := F) (H := H) fun o => ?_
  rw [← coeff_map, hq o, coeff_zero]

section Level
variable {G : ℕ → ℕ} (hG : ValuationCondition G) {i b : ℕ}
include hG

theorem sizeLePow_63 {p : (subringInProof_31 F H)[X]}
    (hp : ∀ o, (sizeMax (F o) (H o)).starRingEndEqPadicAlgCl.size (p.map (subringInProof_31.valueImpl o)) ≤ G^[i] b) :
    (sizeSizeZero_2 F H).starRingEndEqPadicAlgCl.size p ≤ G^[i + 2] b := by
  have hp' : ∀ o, (p.map (subringInProof_31.valueImpl o)).natDegree ≤ G^[i] b := fun o =>
    (sizeMax (F o) (H o)).minpolyBound hG (hp o)
  have hdegImpl : p.natDegree ≤ G^[i] b :=
    natDegreeLeD_13 (S := F) (fun o => subringInProof_31.valueImpl o) (fun r hr => valueEqZero_378 hr) hp'
  refine (sizeSizeZero_2 F H).sizeLePow_11 hG (hG.up hdegImpl (Nat.le_succ i)) fun k => ?_
  refine sizeIffSizeMax.mpr fun o => ?_
  have h := (sizeMax (F o) (H o)).aevalIdentityLeMax hG (hp o) k
  rw [coeff_map] at h
  exact h

theorem sizeLePow_55 {p : (subringInProof_31 F H)[X][Y]}
    (hp : ∀ o, (sizeMax (F o) (H o)).finsuppEqAdd.size (p.map (mapRingHom (subringInProof_31.valueImpl o))) ≤ G^[i] b) :
    (sizeSizeZero_2 F H).finsuppEqAdd.size p ≤ G^[i + 4] b := by
  have hp' : ∀ o, (p.map (mapRingHom (subringInProof_31.valueImpl o))).natDegree ≤ G^[i] b := fun o =>
    (sizeMax (F o) (H o)).starRingEndEqPadicAlgCl.minpolyBound hG (hp o)
  have hdegImpl : p.natDegree ≤ G^[i] b :=
    natDegreeLeD_13 (S := fun o => (F o)[X]) (fun o => mapRingHom (subringInProof_31.valueImpl o))
      (fun q hq => qEqZero_18 hq) hp'
  refine (sizeSizeZero_2 F H).starRingEndEqPadicAlgCl.sizeLePow_11 hG (i := i + 3) (hG.up hdegImpl (by omega)) fun l => ?_
  refine sizeLePow_63 hG (i := i + 1) fun o => ?_
  have h := (sizeMax (F o) (H o)).starRingEndEqPadicAlgCl.aevalIdentityLeMax hG (hp o) l
  rw [coeff_map] at h
  exact h

theorem iciBound (P : ∀ o, (F o)[X][Y]) (hP : ∀ o, (sizeMax (F o) (H o)).finsuppEqAdd.size (P o) ≤ G^[i] b) :
    ∃ p : (subringInProof_31 F H)[X][Y], (∀ o, p.map (mapRingHom (subringInProof_31.valueImpl o)) = P o) ∧
      (sizeSizeZero_2 F H).finsuppEqAdd.size p ≤ G^[i + 4] b := by
  have hc : ∀ o j, (sizeMax (F o) (H o)).starRingEndEqPadicAlgCl.size ((P o).coeff j) ≤ G^[i + 1] b :=
    fun o j => (sizeMax (F o) (H o)).starRingEndEqPadicAlgCl.aevalIdentityLeMax hG (hP o) j
  have hmem : ∀ k j, (fun o => ((P o).coeff j).coeff k) ∈ subringInProof_31 F H := fun k j =>
    subringInProof_31.ringHomIffBind.mpr ⟨(G^[i + 2] b : ℕ), fun o =>
      sizeMaxIffMax.mp ((sizeMax (F o) (H o)).aevalIdentityLeMax hG (hc o j) k)⟩
  obtain ⟨Q, -, -, hQ⟩ := subringInProof_31.natDegreeIdentity_11 P (G^[i + 1] b)
    (fun o => hG.up ((sizeMax (F o) (H o)).starRingEndEqPadicAlgCl.minpolyBound hG (hP o)) (Nat.le_succ i))
    (fun o j => (sizeMax (F o) (H o)).minpolyBound hG (hc o j)) hmem
  exact ⟨Q, hQ, sizeLePow_55 hG fun o => by rw [hQ o]; exact hP o⟩

end Level

end sizeSizeZero_2

end Arithmetic.CurveReduction
