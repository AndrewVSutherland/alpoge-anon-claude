import P.ArithmeticHyperbolicity.BirationalValuations.BirationalData
import P.ArithmeticHyperbolicity.BirationalValuations.AevalIdentity
import P.ArithmeticHyperbolicity.BirationalValuations.FinitePlaceLeFinrank
import P.ArithmeticHyperbolicity.BirationalValuations.FinitePlace

noncomputable section

open MvPolynomial Arithmetic.V Arithmetic.V.SchemeSetting NumberField Module

namespace Arithmetic.BombieriLang.CiSupLeHasFiniteMulSupportTheory

inductive MonicCondition (K L : Type) (n M c s : ℕ) where
  | unit (u : Fin n → L)
  | small (u : Fin n → L) (x : K)
  | eqn (u : Fin n → L) (x : K) (j : Fin c) (b : Fin (M + 1)) (l : Fin s)
  | integer (n : ℕ)

variable {k K : Type} [Field k] [Field K] [Algebra k K] {Y : Model k K} (Δ : ModelCountSizeEqnData Y) (P : AbcStatement.Pair)
  (ι : P.K →+* K) (m : ℕ) {p : ℕ} (f : Fin (p + 1) → K)

abbrev SpacePtsConditionCondition : Type := MonicCondition K P.K P.n Y.M Δ.count Δ.size

def aevalEqn (j : Fin Δ.count) (l : Fin Δ.size) : K := aeval Y.x (Δ.eqn j l)

def adjoinRootMaximalIdeal (u : Fin P.n → P.K) (y : K) (i : Fin (p + 1)) : K := (f i / ι (P.matrixDet u) ^ m) ^ Δ.level / y ^ m

def fieldIdentity : SpacePtsConditionCondition Δ P → Option (Fin P.n → P.K)
  | .unit u => some u
  | .small u _ => some u
  | .eqn u _ _ _ _ => some u
  | .integer _ => none

def IsAdmissibleImpl : SpacePtsConditionCondition Δ P → Prop
  | .unit u => P.matrixDet u ≠ 0
  | .small u x => P.matrixDet u ≠ 0 ∧ x ≠ 0
  | .eqn u x j _ l => P.matrixDet u ≠ 0 ∧ x ≠ 0 ∧ aevalEqn Δ j l ≠ 0
  | .integer _ => True

open Classical in
def unitUniv : SpacePtsConditionCondition Δ P → Finset K
  | .unit u => Finset.univ.image (adjoinRootMaximalIdeal Δ P ι m f u 1) ∪ Finset.univ.image (fun i => ι (u i)) ∪
      Finset.univ.image (fun i => (ι (u i))⁻¹)
  | .small u x => Finset.univ.image (adjoinRootMaximalIdeal Δ P ι m f u (x ^ Δ.level))
  | .eqn u x j b l => Finset.univ.image (adjoinRootMaximalIdeal Δ P ι m f u (x ^ Δ.weight j)) ∪
      Finset.univ.image (fun i => Y.x i / Y.x b) ∪
      {x * Y.x b ^ Δ.deg j / aevalEqn Δ j l, aevalEqn Δ j l / (x * Y.x b ^ Δ.deg j)} ∪
      Finset.univ.image (fun l' => aevalEqn Δ j l' / aevalEqn Δ j l)
  | .integer _ => ∅

open Classical in
def unitSmall : SpacePtsConditionCondition Δ P → Finset K
  | .unit _ => ∅
  | .small _ x => {x}
  | .eqn _ x _ _ _ => {x}
  | .integer n => {((n + 2 : ℕ) : K)}

open Classical in
def isAdmissibleUnitUniv (c : SpacePtsConditionCondition Δ P) : Finset K := if IsAdmissibleImpl Δ P c then unitUniv Δ P ι m f c else ∅

open Classical in
def subringSubringExt (c : SpacePtsConditionCondition Δ P) : Finset K := if IsAdmissibleImpl Δ P c then unitSmall Δ P c else {1}

theorem matrixDetNeZero {c : SpacePtsConditionCondition Δ P} {u : Fin P.n → P.K} (hc : IsAdmissibleImpl Δ P c)
    (hu : fieldIdentity Δ P c = some u) : P.matrixDet u ≠ 0 := by
  cases c <;> simp only [fieldIdentity, Option.some.injEq, reduceCtorEq] at hu <;> subst hu <;>
    simp only [IsAdmissibleImpl] at hc <;> first | exact hc | exact hc.1

theorem cEqInteger {c : SpacePtsConditionCondition Δ P} (hc : fieldIdentity Δ P c = none) : ∃ n, c = .integer n := by
  cases c <;> simp only [fieldIdentity, reduceCtorEq] at hc
  exact ⟨_, rfl⟩

private theorem aMemO_3 {O : ValuationSubring K} {a : K} {e : ℕ} (he : 0 < e) (h : a ^ e ∈ O) : a ∈ O := by
  rw [← O.valuation_le_one_iff] at h ⊢
  rw [map_pow] at h
  exact (pow_le_one_iff he.ne').mp h

private theorem aMemO_8 {O : ValuationSubring K} {a y : K} {e m : ℕ} (he : 0 < e) (hy : y ∈ O)
    (hy0 : y ≠ 0) (h : a ^ e / y ^ m ∈ O) : a ∈ O := by
  refine aMemO_3 he ?_
  rw [← div_mul_cancel₀ (a ^ e) (pow_ne_zero m hy0)]
  exact mul_mem h (pow_mem hy m)

theorem isAdmissibleFieldIdentity {O : ValuationSubring K} {c : SpacePtsConditionCondition Δ P} {u : Fin P.n → P.K} (hc : IsAdmissibleImpl Δ P c)
    (hu : fieldIdentity Δ P c = some u) (hA : ∀ a ∈ isAdmissibleUnitUniv Δ P ι m f c, a ∈ O)
    (hB : ∀ b ∈ subringSubringExt Δ P c, O.valuation b < 1) (i : Fin (p + 1)) : f i / ι (P.matrixDet u) ^ m ∈ O := by
  have hA' : ∀ a ∈ unitUniv Δ P ι m f c, a ∈ O := by simpa only [isAdmissibleUnitUniv, hc, ↓reduceIte] using hA
  have hB' : ∀ b ∈ unitSmall Δ P c, O.valuation b < 1 := by simpa only [subringSubringExt, hc, ↓reduceIte] using hB
  cases c with
  | unit u' =>
    simp only [fieldIdentity, Option.some.injEq] at hu
    subst hu
    have hq := hA' (adjoinRootMaximalIdeal Δ P ι m f u' 1 i) (by simp [unitUniv])
    exact aMemO_8 Δ.valuePos_15 (one_mem O) one_ne_zero hq
  | small u' x =>
    simp only [fieldIdentity, Option.some.injEq] at hu
    subst hu
    have hx0 : x ≠ 0 := hc.2
    have hx : x ∈ O := (O.valuation_le_one_iff x).mp (hB' x (by simp [unitSmall])).le
    have hq := hA' (adjoinRootMaximalIdeal Δ P ι m f u' (x ^ Δ.level) i) (by simp [unitUniv])
    exact aMemO_8 Δ.valuePos_15 (pow_mem hx _) (pow_ne_zero _ hx0) hq
  | eqn u' x j b l =>
    simp only [fieldIdentity, Option.some.injEq] at hu
    subst hu
    have hx0 : x ≠ 0 := hc.2.1
    have hx : x ∈ O := (O.valuation_le_one_iff x).mp (hB' x (by simp [unitSmall])).le
    have hq := hA' (adjoinRootMaximalIdeal Δ P ι m f u' (x ^ Δ.weight j) i) (by simp [unitUniv])
    exact aMemO_8 Δ.valuePos_15 (pow_mem hx _) (pow_ne_zero _ hx0) hq
  | integer n => simp [fieldIdentity] at hu

theorem hNeIsHomogeneous [NumberField k] (integerInProof_17 : NumberFieldModelCondition_7) {τ : Fin p → K} (hSLeUniv : Δ.IndependentRatiosValuationSubring m τ f)
    {h : P.n = p} {τ₀ : Fin P.n → P.K} {f₀ : Fin (p + 1) → P.K} (hbase : ElimInrCondition (k := k) τ f P ι h τ₀ f₀)
    (O : ValuationSubring K) : ∃ c : SpacePtsConditionCondition Δ P, IsAdmissibleImpl Δ P c ∧ (∀ a ∈ isAdmissibleUnitUniv Δ P ι m f c, a ∈ O) ∧
      ∀ b ∈ subringSubringExt Δ P c, O.valuation b < 1 := by
  classical
  rcases valuationMemO (k := k) O with ⟨n, hn⟩ | hk
  · refine ⟨.integer n, trivial, ?_, ?_⟩
    · simp [isAdmissibleUnitUniv, IsAdmissibleImpl, unitUniv]
    · simpa [subringSubringExt, IsAdmissibleImpl, unitSmall] using hn
  obtain ⟨u, y, hJImpl, hy0, hq, hcaseImpl⟩ := integerInProof_17 k K Y Δ p m τ f P ι h τ₀ f₀ hSLeUniv hbase O hk
  rcases hcaseImpl with ⟨hu, rfl⟩ | ⟨x, hx, rfl | ⟨j, ⟨b, l, hb, hvImpl, hmax⟩, rfl⟩⟩
  · have hV : IsAdmissibleImpl Δ P (.unit u) := hJImpl
    refine ⟨.unit u, hV, ?_, ?_⟩
    · simp only [isAdmissibleUnitUniv, hV, ↓reduceIte, unitUniv, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
      rintro a ((⟨i, rfl⟩ | ⟨i, rfl⟩) | ⟨i, rfl⟩)
      · exact hq i
      · exact (O.valuation_le_one_iff _).mp (hu i).le
      · exact (O.valuation_le_one_iff _).mp (by rw [map_inv₀, hu i, inv_one])
    · simp [subringSubringExt, hV, unitSmall]
  · have hx0 : x ≠ 0 := by
      rintro rfl
      exact hy0 (zero_pow Δ.valuePos_15.ne')
    have hV : IsAdmissibleImpl Δ P (.small u x) := ⟨hJImpl, hx0⟩
    refine ⟨.small u x, hV, ?_, ?_⟩
    · simp only [isAdmissibleUnitUniv, hV, ↓reduceIte, unitUniv, Finset.mem_image, Finset.mem_univ, true_and]
      rintro a ⟨i, rfl⟩
      exact hq i
    · simpa [subringSubringExt, hV, unitSmall] using hx
  · have hxb : Y.x b ^ Δ.deg j ≠ 0 := pow_ne_zero _ (Y.x_ne b)
    have hv' : O.valuation x = O.valuation (aevalEqn Δ j l / Y.x b ^ Δ.deg j) := hvImpl
    have hE : aevalEqn Δ j l ≠ 0 := by
      intro hE
      obtain ⟨l', hl'⟩ := Δ.proper j
      have h0 := hmax l'
      rw [show aeval Y.x (Δ.eqn j l) = 0 from hE, map_zero, le_zero_iff, Valuation.zero_iff] at h0
      exact hl' h0
    have hdescInProof_2 : O.valuation (aevalEqn Δ j l / Y.x b ^ Δ.deg j) ≠ 0 :=
      (Valuation.ne_zero_iff _).mpr (div_ne_zero hE hxb)
    have hx0 : x ≠ 0 := by
      rintro rfl
      rw [map_zero] at hv'
      exact hdescInProof_2 hv'.symm
    have hV : IsAdmissibleImpl Δ P (.eqn u x j b l) := ⟨hJImpl, hx0, hE⟩
    have hunit : O.valuation (x * Y.x b ^ Δ.deg j / aevalEqn Δ j l) = 1 := by
      rw [show x * Y.x b ^ Δ.deg j / aevalEqn Δ j l = x / (aevalEqn Δ j l / Y.x b ^ Δ.deg j) by
        field_simp, map_div₀, hv', div_self hdescInProof_2]
    refine ⟨.eqn u x j b l, hV, ?_, ?_⟩
    · simp only [isAdmissibleUnitUniv, hV, ↓reduceIte, unitUniv, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and,
        Finset.mem_insert, Finset.mem_singleton]
      rintro a (((⟨i, rfl⟩ | ⟨i, rfl⟩) | rfl | rfl) | ⟨l', rfl⟩)
      · exact hq i
      · exact hb i
      · exact (O.valuation_le_one_iff _).mp hunit.le
      · refine (O.valuation_le_one_iff _).mp ?_
        rw [← inv_div, map_inv₀, hunit, inv_one]
      · refine (O.valuation_le_one_iff _).mp ?_
        rw [map_div₀]
        exact div_le_one_of_le₀ (hmax l') zero_le
    · simpa [subringSubringExt, hV, unitSmall] using hx

end Arithmetic.BombieriLang.CiSupLeHasFiniteMulSupportTheory
