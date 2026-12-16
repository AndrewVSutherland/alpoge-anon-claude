import P.CurvesOverFunctionFields.HeightDuality.AInter

noncomputable section

namespace Arithmetic.ModuliHeights.HeightDuality

open FunctionFieldCurves IntermediateField Module Set
open scoped NNReal

section
variable {ι M : Type}

theorem oneLeMax (u : ι → ℝ≥0) (s : Finset ι) : 1 ≤ size u s := le_sup_left

theorem sizeBound_3 (u : ι → ℝ≥0) {s : Finset ι} {i : ι} (h : i ∈ s) : u i ≤ size u s :=
  (Finset.le_sup h).trans le_sup_right

theorem cardLePow {u : ι → ℝ≥0} {s : Finset ι} {c : ℝ≥0} : size u s ≤ c ↔ 1 ≤ c ∧ ∀ i ∈ s, u i ≤ c := by
  simp [size]

theorem sizePos (u : ι → ℝ≥0) (s : Finset ι) : 0 < (size u s : ℝ) :=
  NNReal.coe_pos.2 (one_pos.trans_le (oneLeMax u s))

variable [Field M]

theorem expEqSize (a : ι → M) (s : Finset ι) (v : Valuation M ℝ≥0) :
    Real.exp (isAlgClosedIsLocalRing a s v) = size (fun i => v (a i)) s := Real.exp_log (sizePos _ _)

theorem valueNonneg_73 (a : ι → M) (s : Finset ι) : 0 ≤ isAlgClosedIsLocalRing a s := fun _ =>
  Real.log_nonneg (by exact_mod_cast oneLeMax _ _)

end

section
variable {F M : Type} [Field F] [Field M] [Algebra F M] {φ ψ : Valuation M ℝ≥0 → ℝ} {f g : M}

theorem SourceContDiffAtCondition.finitePlaceLeOne {v : Valuation M ℝ≥0} (h : SourceContDiffAtCondition F v) (c : F) : v (algebraMap F M c) ≤ 1 := by
  by_cases hc : c = 0
  · simp [hc]
  · exact (h c hc).le

theorem ValuationMvPolynomialCondition.mono (h : φ ≤ ψ) : ValuationMvPolynomialCondition F φ ⊆ ValuationMvPolynomialCondition F ψ := fun _ hf v hvImpl => (hf v hvImpl).trans (Real.exp_le_exp.2 (h v))

theorem ValuationMvPolynomialCondition.mul (hf : f ∈ ValuationMvPolynomialCondition F φ) (hg : g ∈ ValuationMvPolynomialCondition F ψ) : f * g ∈ ValuationMvPolynomialCondition F (φ + ψ) := fun v hvImpl => by
  rw [map_mul, NNReal.coe_mul, Pi.add_apply, Real.exp_add]
  exact mul_le_mul (hf v hvImpl) (hg v hvImpl) (by positivity) (by positivity)

theorem ValuationMvPolynomialCondition.const (c : F) : algebraMap F M c ∈ ValuationMvPolynomialCondition F (0 : Valuation M ℝ≥0 → ℝ) := fun v hvImpl => by
  simpa using hvImpl.finitePlaceLeOne c

theorem ValuationMvPolynomialCondition.ackMembership : (1 : M) ∈ ValuationMvPolynomialCondition F (0 : Valuation M ℝ≥0 → ℝ) := by simpa using ValuationMvPolynomialCondition.const (M := M) (1 : F)

theorem ValuationMvPolynomialCondition.pow (hf : f ∈ ValuationMvPolynomialCondition F φ) (n : ℕ) : f ^ n ∈ ValuationMvPolynomialCondition F (n • φ) := by
  induction n with
  | zero => simpa using ValuationMvPolynomialCondition.ackMembership
  | succ n ih => rw [pow_succ, succ_nsmul]; exact ValuationMvPolynomialCondition.mul ih hf

theorem ValuationMvPolynomialCondition.inlMemInr {ι : Type} (s : Finset ι) {f : ι → M} {φ : ι → Valuation M ℝ≥0 → ℝ} (h : ∀ i ∈ s, f i ∈ ValuationMvPolynomialCondition F (φ i)) :
    ∏ i ∈ s, f i ∈ ValuationMvPolynomialCondition F (∑ i ∈ s, φ i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using ValuationMvPolynomialCondition.ackMembership
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi]
    exact ValuationMvPolynomialCondition.mul (h i (by simp)) (ih fun j hj => h j (by simp [hj]))

theorem ValuationMvPolynomialCondition.isAlgClosedIsLocalRing {ι : Type} (a : ι → M) {s : Finset ι} {i : ι} (h : i ∈ s) : a i ∈ ValuationMvPolynomialCondition F (isAlgClosedIsLocalRing a s) := fun v _ => by
  rw [expEqSize]; exact_mod_cast sizeBound_3 (fun i => v (a i)) h

variable (F φ) in
def submoduleInProof_400 : Submodule F M where
  carrier := ValuationMvPolynomialCondition F φ
  zero_mem' v _ := by simpa using (Real.exp_pos _).le
  add_mem' {a b} ha hb v hvImpl := by
    refine le_trans (NNReal.coe_le_coe.2 (v.map_add a b)) ?_
    rw [NNReal.coe_max]; exact max_le (ha v hvImpl) (hb v hvImpl)
  smul_mem' c a ha := by
    rw [Algebra.smul_def]; simpa using ValuationMvPolynomialCondition.mul (ValuationMvPolynomialCondition.const c) ha

theorem ValuationMvPolynomialCondition.isUnitGtElim {S : Set M} (h : S ⊆ ValuationMvPolynomialCondition F φ) (hf : f ∈ Submodule.span F S) : f ∈ ValuationMvPolynomialCondition F φ :=
  Submodule.span_le (p := submoduleInProof_400 F φ) |>.2 h hf

theorem ValuationMvPolynomialCondition.sInclusion {ι : Type} (a : ι → M) (s : Finset ι) :
    f ∈ ValuationMvPolynomialCondition F (φ - HeightDuality.isAlgClosedIsLocalRing a s) ↔ f ∈ ValuationMvPolynomialCondition F φ ∧ ∀ i ∈ s, f * a i ∈ ValuationMvPolynomialCondition F φ := by
  refine ⟨fun h => ⟨ValuationMvPolynomialCondition.mono (sub_le_self _ (valueNonneg_73 a s)) h, fun i hi => ?_⟩, fun h v hvImpl => ?_⟩
  · simpa using ValuationMvPolynomialCondition.mul h (ValuationMvPolynomialCondition.isAlgClosedIsLocalRing a hi)
  · rw [Pi.sub_apply, Real.exp_sub, expEqSize, le_div_iff₀ (sizePos _ _)]
    have : v f * size (fun i => v (a i)) s ≤ NNReal.mk (Real.exp (φ v)) (Real.exp_pos _).le := by
      rw [size, NNReal.mul_sup, NNReal.mul_finset_sup, mul_one, sup_le_iff, Finset.sup_le_iff]
      exact ⟨h.1 v hvImpl, fun i hi => by rw [← map_mul]; exact h.2 i hi v hvImpl⟩
    exact_mod_cast this

theorem EffectiveFormImpl.effectiveFormMembership_3 (h : 0 ≤ φ) : φ ∈ EffectiveFormImpl F := ⟨1, one_ne_zero, ValuationMvPolynomialCondition.mono h ValuationMvPolynomialCondition.ackMembership⟩

theorem EffectiveFormImpl.add (h : φ ∈ EffectiveFormImpl F) (h' : ψ ∈ EffectiveFormImpl F) : φ + ψ ∈ EffectiveFormImpl F :=
  let ⟨f, pairIdentity, hf⟩ := h
  let ⟨g, g0Impl, hg⟩ := h'
  ⟨f * g, mul_ne_zero pairIdentity g0Impl, ValuationMvPolynomialCondition.mul hf hg⟩

theorem EffectiveFormImpl.valuationLeSize (h : φ ∈ EffectiveFormImpl F) (n : ℕ) : n • φ ∈ EffectiveFormImpl F :=
  let ⟨f, pairIdentity, hf⟩ := h
  ⟨f ^ n, pow_ne_zero n pairIdentity, ValuationMvPolynomialCondition.pow hf n⟩

theorem AtTopDimCondition.mono {A B : Finset M} (h : AtTopDimCondition F A) (hAB : A ⊆ B) : AtTopDimCondition F B :=
  ⟨fun z => (h.1 z).tower_top_of_subalgebra_le (A := (adjoin F (A : Set M)).toSubalgebra)
    (B := (adjoin F (B : Set M)).toSubalgebra) (adjoin.mono F _ _ hAB)⟩

variable {S T : Set M} {d e : ℕ}

theorem SrcCompatAevalIffTgtData.aevalIff : SrcCompatAevalIffTgtData F S 0 := ⟨Fin.elim0, fun i => i.elim0, linearIndependent_empty_type⟩

theorem SrcCompatAevalIffTgtData.mono (h : SrcCompatAevalIffTgtData F S d) (hS : S ⊆ T) : SrcCompatAevalIffTgtData F T d :=
  let ⟨f, hf, hl⟩ := h
  ⟨f, fun i => hS (hf i), hl⟩

theorem SrcCompatAevalIffTgtData.equivFinCastLE {ι : Type} [Fintype ι] (f : ι → M) (hf : ∀ i, f i ∈ S) (hl : LinearIndependent F f)
    (h : d ≤ Fintype.card ι) : SrcCompatAevalIffTgtData F S d :=
  ⟨fun i => f ((Fintype.equivFin ι).symm (i.castLE h)), fun _ => hf _,
    hl.comp _ ((Fintype.equivFin ι).symm.injective.comp (Fin.castLE_injective h))⟩

theorem IdealIsPrimeCondition.mono (h : IdealIsPrimeCondition F T d) (hS : S ⊆ T) (hd : d ≤ e) : IdealIsPrimeCondition F S e := fun n hn => (h n (hn.mono hS)).trans hd

theorem IdealIsPrimeCondition.existsPoint (h : IdealIsPrimeCondition F S d) : ∃ e, SrcCompatAevalIffTgtData F S e ∧ IdealIsPrimeCondition F S e := by
  classical
  exact ⟨Nat.findGreatest (SrcCompatAevalIffTgtData F S) d, Nat.findGreatest_spec d.zero_le SrcCompatAevalIffTgtData.aevalIff,
    fun n hn => Nat.le_findGreatest (h n hn) hn⟩

theorem IdealIsPrimeCondition.combIdentity (h : IdealIsPrimeCondition F S d) : ∃ (e : ℕ) (g : Fin e → M), e ≤ d ∧ (∀ i, g i ∈ S) ∧
    LinearIndependent F g ∧ S ⊆ Submodule.span F (range g) := by
  obtain ⟨e, ⟨g, hg, hl⟩, he⟩ := h.existsPoint
  refine ⟨e, g, h e ⟨g, hg, hl⟩, hg, hl, fun z hz => by_contra fun hn => ?_⟩
  exact absurd (he (e + 1) ⟨Fin.cons z g, Fin.cases hz hg, hl.finCons hn⟩) (by omega)

end

section
variable {G : Type} [AddCommGroup G] {C SubringUnivCondition : Set G} {A : G}

theorem IsOpenIsOpenConnConnData.lMembership (h : IsOpenIsOpenConnConnData C SubringUnivCondition) (hA : A ∈ C) {n : ℕ} (hn : 0 < n) : n • A ∈ C := by
  induction n, hn using Nat.le_induction with
  | base => simpa using hA
  | succ n _ ih => rw [succ_nsmul]; exact h.coeffIdentity _ ih _ hA

theorem IsOpenIsOpenConnConnData.succSuccNsmulMem (h : IsOpenIsOpenConnConnData C SubringUnivCondition) (hA : A ∈ SubringUnivCondition) (n : ℕ) : n • A ∈ SubringUnivCondition := by
  induction n with
  | zero => simpa using h.zero
  | succ n ih => rw [succ_nsmul]; exact h.hAddMembership _ ih _ hA

end

end Arithmetic.ModuliHeights.HeightDuality
