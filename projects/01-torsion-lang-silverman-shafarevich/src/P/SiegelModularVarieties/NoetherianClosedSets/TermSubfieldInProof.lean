import Mathlib
import P.SiegelModularVarieties.NoetherianClosedSets.BinaryPolynomial
set_option autoImplicit false

open MvPolynomial

namespace SiegelModularVarieties.F

local notation "subfieldInProof" b => IntermediateField.adjoin ℚ (Set.range b)

private theorem finiteDimensionalLeMul (s : Finset ℂ) :
    ∃ (r e : ℕ) (b : Fin r → ℂ), AlgebraicIndependent ℚ b ∧
      ∀ (d : ℕ) (L : IntermediateField (Subfield.closure (s : Set ℂ)) ℂ),
        FiniteDimensional (Subfield.closure (s : Set ℂ)) L →
        Module.finrank (Subfield.closure (s : Set ℂ)) L ≤ d → ∀ T : Set ℂ, T ⊆ L →
        FiniteDimensional (subfieldInProof b) (IntermediateField.adjoin (subfieldInProof b) T) ∧
          Module.finrank (subfieldInProof b) (IntermediateField.adjoin (subfieldInProof b) T) ≤ e * d := by
  classical
  obtain ⟨B, hB⟩ := (AlgebraicIndependent.matroid ℚ ℂ).exists_isBasis (s : Set ℂ)
  obtain ⟨hind, hBs, halg⟩ := AlgebraicIndependent.matroid_isBasis_iff.mp hB
  have hCardinalIdentity : B.Finite := s.finite_toSet.subset hBs
  have : Finite B := hCardinalIdentity.to_subtype
  let φ : Fin (Nat.card B) ≃ B := (Finite.equivFin B).symm
  let b : Fin (Nat.card B) → ℂ := fun i => (φ i : ℂ)
  have hbind : AlgebraicIndependent ℚ b := hind.comp φ φ.injective
  have hrange : Set.range b = B := by
    ext y
    constructor
    · rintro ⟨i, rfl⟩
      exact (φ i).2
    · intro hy
      exact ⟨φ.symm ⟨y, hy⟩, by simp only [b, Equiv.apply_symm_apply]⟩
  set F := Subfield.closure (s : Set ℂ) with hF
  set K0 := IntermediateField.adjoin ℚ (Set.range b) with hK0
  have hAdjoinIdentity_3 : ∀ y ∈ K0, y ∈ F := by
    intro y hy
    have hle : K0.toSubfield ≤ F := by
      rw [hK0, IntermediateField.adjoin_toSubfield]
      refine Subfield.closure_le.mpr (Set.union_subset ?_ ?_)
      · rintro _ ⟨q, rfl⟩
        exact SubfieldClass.ratCast_mem F q
      · rw [hrange]
        exact hBs.trans Subfield.subset_closure
    exact hle hy
  let ι : K0 →+* F :=
    { toFun := fun k => ⟨k.1, hAdjoinIdentity_3 k.1 k.2⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  let _ : Algebra K0 F := ι.toAlgebra
  have : IsScalarTower K0 F ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  set K1 := IntermediateField.adjoin K0 (s : Set ℂ) with hK1
  have hint : ∀ y ∈ (s : Set ℂ), IsIntegral K0 y := by
    intro y hy
    have h1 : IsAlgebraic (Algebra.adjoin ℚ B) y := halg y hy
    rw [← hrange] at h1
    have h2 : IsAlgebraic K0.toSubalgebra y :=
      h1.tower_top_of_subalgebra_le (IntermediateField.algebra_adjoin_le_adjoin ℚ _)
    exact h2.isIntegral
  have : Finite (s : Set ℂ) := s.finite_toSet.to_subtype
  have hFiniteDimensionalEqIntermediate_3 : FiniteDimensional K0 K1 := IntermediateField.finiteDimensional_adjoin hint
  have hFinrankEqBy_13 : ∀ y ∈ F, y ∈ K1 := by
    intro y hy
    have hle : F ≤ K1.toSubfield :=
      Subfield.closure_le.mpr (fun z hz => IntermediateField.subset_adjoin K0 _ hz)
    exact hle hy
  let hEqInProof_64 : F →ₗ[K0] K1 :=
    { toFun := fun f => ⟨f.1, hFinrankEqBy_13 f.1 f.2⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have : FiniteDimensional K0 F :=
    FiniteDimensional.of_injective hEqInProof_64 (fun f g h => Subtype.ext (congrArg (fun z : K1 => (z : ℂ)) h))
  refine ⟨Nat.card B, Module.finrank K0 F, b, hbind, ?_⟩
  intro d L hfd hd T hT
  have : FiniteDimensional F L := hfd
  have : FiniteDimensional K0 L := FiniteDimensional.trans K0 F L
  have hAddOrderOfEqN : ∀ y ∈ IntermediateField.adjoin K0 T, y ∈ L := by
    intro y hy
    have hle : IntermediateField.adjoin K0 T ≤ L.restrictScalars K0 :=
      IntermediateField.adjoin_le_iff.mpr (fun z hz => by
        rw [SetLike.mem_coe, IntermediateField.mem_restrictScalars]
        exact hT hz)
    have := hle hy
    rwa [IntermediateField.mem_restrictScalars] at this
  let toL : IntermediateField.adjoin K0 T →ₗ[K0] L :=
    { toFun := fun y => ⟨y.1, hAddOrderOfEqN y.1 y.2⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hinj : Function.Injective toL := fun f g h => Subtype.ext (congrArg (fun z : L => (z : ℂ)) h)
  refine ⟨FiniteDimensional.of_injective toL hinj, ?_⟩
  calc Module.finrank K0 (IntermediateField.adjoin K0 T) ≤ Module.finrank K0 L :=
        LinearMap.finrank_le_finrank_of_injective hinj
    _ = Module.finrank K0 F * Module.finrank F L := (Module.finrank_mul_finrank K0 F L).symm
    _ ≤ Module.finrank K0 F * d := Nat.mul_le_mul_left _ hd

private theorem algebraicIndependentAlgebraic_4 {r : ℕ} {b : Fin r → ℂ} (hb : AlgebraicIndependent ℚ b) :
    AlgebraicIndependent AlgebraicNumbersImpl b := by
  exact hb.extendScalars (algebraicClosure ℚ ℂ)

private theorem evalNeZero_19 {r : ℕ} (D : MvPolynomial (Fin r) ℂ) (hD : D ≠ 0) :
    ∃ q : Fin r → ℚ, eval (fun i => (q i : ℂ)) D ≠ 0 := by
  by_contra hq
  push Not at hq
  refine hD (funext_set (fun _ => Set.range ((↑) : ℚ → ℂ))
    (fun _ => Set.infinite_range_of_injective Rat.cast_injective) fun y hy => ?_)
  choose q hq' using fun i => hy i (Set.mem_univ i)
  have hy' : y = fun i => (q i : ℂ) := funext fun i => (hq' i).symm
  rw [hy', hq q, map_zero]

private theorem mvPolynomialEqAlgebraMap {r : ℕ} (b : Fin r → ℂ) {ι : Type} [Fintype ι]
    (f : ι → ℂ) (hf : ∀ i, f i ∈ IntermediateField.adjoin ℚ (Set.range b)) :
    ∃ Q ∈ Algebra.adjoin ℚ (Set.range b), Q ≠ 0 ∧
      ∀ i, Q * f i ∈ Algebra.adjoin ℚ (Set.range b) := by
  classical
  have hden : ∀ i, ∃ q ∈ Algebra.adjoin ℚ (Set.range b), q ≠ 0 ∧
      q * f i ∈ Algebra.adjoin ℚ (Set.range b) := by
    intro i
    obtain ⟨u, hu, v, hvImpl, he⟩ := IntermediateField.mem_adjoin_iff_div.mp (hf i)
    by_cases hv0Impl : v = 0
    · refine ⟨1, Subalgebra.one_mem _, one_ne_zero, ?_⟩
      rw [he, hv0Impl, div_zero, mul_zero]
      exact Subalgebra.zero_mem _
    · refine ⟨v, hvImpl, hv0Impl, ?_⟩
      have hvu : v * (u / v) = u := by field_simp
      rw [he, hvu]
      exact hu
  choose q hq hq0Impl hqf using hden
  refine ⟨∏ i, q i, Subalgebra.prod_mem _ fun i _ => hq i,
    Finset.prod_ne_zero_iff.mpr fun i _ => hq0Impl i, fun i => ?_⟩
  rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ i), mul_assoc]
  exact Subalgebra.mul_mem _ (Subalgebra.prod_mem _ fun j _ => hq j) (hqf i)

private theorem adjoinDistinct {r : ℕ} (b : Fin r → ℂ) {κ : Type} [Fintype κ]
    (x : κ → ℂ) (N : ℕ)
    (hfin : FiniteDimensional (subfieldInProof b) (IntermediateField.adjoin (subfieldInProof b) (Set.range x)))
    (hN : Module.finrank (subfieldInProof b) (IntermediateField.adjoin (subfieldInProof b) (Set.range x)) ≤ N) :
    ∃ (n : ℕ) (w : Fin n → ℂ) (Q : ℂ) (P : κ → Fin n → Fin n → ℂ) (U : Fin n → ℂ), n ≤ N ∧
      (∀ j, w j ∈ Algebra.adjoin ℚ (Set.range x)) ∧ Q ∈ Algebra.adjoin ℚ (Set.range b) ∧ Q ≠ 0 ∧
      (∀ c i j, P c i j ∈ Algebra.adjoin ℚ (Set.range b)) ∧
      (∀ j, U j ∈ Algebra.adjoin ℚ (Set.range b)) ∧
      (∀ c i, Q * (x c * w i) = ∑ j, P c i j * w j) ∧ Q = ∑ j, U j * w j := by
  classical
  set K0 := IntermediateField.adjoin ℚ (Set.range b) with hK0
  set E := IntermediateField.adjoin K0 (Set.range x) with hE
  set S := Algebra.adjoin ℚ (Set.range x) with hS
  have hSE : ∀ y ∈ S, y ∈ E := by
    intro y hy
    refine Algebra.adjoin_induction (fun z hz => IntermediateField.subset_adjoin _ _ hz)
      (fun q => ?_) (fun _ _ _ _ h1 h2 => E.add_mem h1 h2) (fun _ _ _ _ h1 h2 => E.mul_mem h1 h2) hy
    rw [eq_ratCast]
    exact SubfieldClass.ratCast_mem E q
  let V : Submodule K0 ℂ := Submodule.span K0 (S : Set ℂ)
  have hzInProof : V ≤ Subalgebra.toSubmodule E.toSubalgebra :=
    Submodule.span_le.mpr fun y hy => hSE y hy
  have hEfin : FiniteDimensional K0 (Subalgebra.toSubmodule E.toSubalgebra) := hfin
  have hFiniteDimensionalEqSubmodule : FiniteDimensional K0 V := Submodule.finiteDimensional_of_le hzInProof
  have ratFunc_85 : Module.finrank K0 V ≤ N :=
    (Submodule.finrank_mono hzInProof).trans hN
  obtain ⟨t, htS, hspanImpl, hli⟩ := exists_linearIndependent K0 (S : Set ℂ)
  let g : t → V := fun y => ⟨y, Submodule.subset_span (htS y.2)⟩
  have hg : LinearIndependent K0 g := LinearIndependent.of_comp V.subtype hli
  have : Finite t := hg.finite
  let _ : Fintype t := Fintype.ofFinite t
  have hcard : Fintype.card t ≤ N := (hg.fintype_card_le_finrank).trans ratFunc_85
  let enum := Fintype.equivFin t
  let w : Fin (Fintype.card t) → ℂ := fun j => (enum.symm j : ℂ)
  have hrange : Set.range w = t := by
    ext y
    constructor
    · rintro ⟨j, rfl⟩
      exact (enum.symm j).2
    · intro hy
      exact ⟨enum ⟨y, hy⟩, by simp [w]⟩
  have hwS : ∀ j, w j ∈ S := fun j => htS (enum.symm j).2
  have hmemV : ∀ y ∈ S, y ∈ Submodule.span K0 (Set.range w) := by
    intro y hy
    rw [hrange, hspanImpl]
    exact Submodule.subset_span hy
  have hxS : ∀ c, x c ∈ S := fun c => Algebra.subset_adjoin ⟨c, rfl⟩
  choose a ha using fun c i => Submodule.mem_span_range_iff_exists_fun K0 |>.mp
    (hmemV _ (S.mul_mem (hxS c) (hwS i)))
  obtain ⟨u, hu⟩ := Submodule.mem_span_range_iff_exists_fun K0 |>.mp (hmemV 1 S.one_mem)
  obtain ⟨Q, hQ, hAevalGtElim, hQf⟩ := mvPolynomialEqAlgebraMap b
    (Sum.elim (fun p : κ × Fin (Fintype.card t) × Fin (Fintype.card t) => (a p.1 p.2.1 p.2.2 : ℂ))
      (fun j => (u j : ℂ))) (fun i => by cases i <;> simp)
  refine ⟨Fintype.card t, w, Q, fun c i j => Q * a c i j, fun j => Q * u j, hcard,
    fun j => hwS j, hQ, hAevalGtElim, fun c i j => hQf (Sum.inl (c, i, j)), fun j => hQf (Sum.inr j),
    fun c i => ?_, ?_⟩
  · rw [← ha c i, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Algebra.smul_def, IntermediateField.algebraMap_apply, mul_assoc]
  · conv_lhs => rw [← mul_one Q, ← hu, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Algebra.smul_def, IntermediateField.algebraMap_apply, mul_assoc]

private theorem subfieldInProof_102 {κ : Type} [Fintype κ] (x : κ → ℂ) {n : ℕ} (v : Fin n → ℂ)
    (h1 : (1 : ℂ) ∈ Submodule.span (⊥ : Subfield ℂ) (Set.range v))
    (hmul : ∀ c i, x c * v i ∈ Submodule.span (⊥ : Subfield ℂ) (Set.range v)) :
    IntermediateFieldFiniteDimensional (⊥ : Subfield ℂ) n x := by
  set V := Submodule.span (⊥ : Subfield ℂ) (Set.range v)
  have hxV : ∀ c, ∀ y ∈ V, x c * y ∈ V := by
    intro c y hy
    induction hy using Submodule.span_induction with
    | mem y hy => obtain ⟨i, rfl⟩ := hy; exact hmul c i
    | zero => simp
    | add a b _ _ ha hb => rw [mul_add]; exact V.add_mem ha hb
    | smul r a _ ha => rw [mul_smul_comm]; exact V.smul_mem r ha
  set S := Algebra.adjoin (⊥ : Subfield ℂ) (Set.range x)
  have hSV : ∀ p ∈ S, ∀ y ∈ V, p * y ∈ V := by
    intro p hp
    induction hp using Algebra.adjoin_induction with
    | mem p hp => obtain ⟨c, rfl⟩ := hp; exact hxV c
    | algebraMap r => intro y hy; rw [← Algebra.smul_def]; exact V.smul_mem r hy
    | add p q _ _ hp hq => intro y hy; rw [add_mul]; exact V.add_mem (hp y hy) (hq y hy)
    | mul p q _ _ hp hq => intro y hy; rw [mul_assoc]; exact hp _ (hq y hy)
  have hle : Subalgebra.toSubmodule S ≤ V := by
    intro p hp
    simpa using hSV p hp 1 h1
  have : FiniteDimensional (⊥ : Subfield ℂ) V :=
    FiniteDimensional.span_of_finite _ (Set.finite_range v)
  have : FiniteDimensional (⊥ : Subfield ℂ) (Subalgebra.toSubmodule S) :=
    Submodule.finiteDimensional_of_le hle
  have hrank : Module.finrank (⊥ : Subfield ℂ) (Subalgebra.toSubmodule S) ≤ n :=
    (Submodule.finrank_mono hle).trans ((finrank_range_le_card v).trans (by simp))
  have hint : ∀ y ∈ Set.range x, IsIntegral (⊥ : Subfield ℂ) y := fun y hy =>
    IsIntegral.of_mem_of_fg S (Module.Finite.iff_fg.mp inferInstance) y
      (Algebra.subset_adjoin hy)
  refine ⟨IntermediateField.adjoin (⊥ : Subfield ℂ) (Set.range x), ?_, ?_, ?_⟩
  · exact IntermediateField.finiteDimensional_adjoin (fun y hy => hint y hy)
  · rw [← IntermediateField.finrank_eq_finrank_subalgebra,
      IntermediateField.adjoin_toSubalgebra_of_isAlgebraic (fun y hy => (hint y hy).isAlgebraic)]
    exact hrank
  · intro c₀ c
    exact div_mem (IntermediateField.subset_adjoin _ _ ⟨c, rfl⟩)
      (IntermediateField.subset_adjoin _ _ ⟨c₀, rfl⟩)

private theorem algebraMapEqNatDegree {κ : Type} (P : MvPolynomial κ ℂ)
    (hP : ∀ m, P.coeff m ∈ AlgebraicNumbersImpl) : ∃ P' : MvPolynomial κ AlgebraicNumbersImpl, map (algebraMap AlgebraicNumbersImpl ℂ) P' = P := by
  have : P ∈ Set.range (map (algebraMap AlgebraicNumbersImpl ℂ) : MvPolynomial κ AlgebraicNumbersImpl → MvPolynomial κ ℂ) := by
    rw [MvPolynomial.mem_range_map_iff_coeffs_subset]
    intro c hc
    obtain ⟨m, -, rfl⟩ := MvPolynomial.mem_coeffs_iff.mp hc
    exact ⟨⟨P.coeff m, hP m⟩, rfl⟩
  exact this

private theorem yMemR {K : Subfield ℂ} (R : Subalgebra K ℂ) {S : Set ℂ}
    (hS : S ⊆ R) {y : ℂ} (hy : y ∈ Algebra.adjoin ℚ S) : y ∈ R := by
  induction hy using Algebra.adjoin_induction with
  | mem y hy => exact hS hy
  | algebraMap q =>
      have hq : ((q : ℂ)) ∈ K := SubfieldClass.ratCast_mem K q
      have h := R.algebraMap_mem (⟨q, hq⟩ : K)
      convert h using 1
      rw [eq_ratCast]
      rfl
  | add _ _ _ _ h₁ h₂ => exact R.add_mem h₁ h₂
  | mul _ _ _ _ h₁ h₂ => exact R.mul_mem h₁ h₂

end SiegelModularVarieties.F

open SiegelModularVarieties.F

theorem SiegelModularVarieties.F.hboundRangeMap : SiegelModularVarieties.F.IsDomainFiniteTypeCondition → SiegelModularVarieties.F.MvPolynomialSubfieldCondition := by
  intro enumInProof_2 s
  obtain ⟨r, e, b, hb, hbound⟩ := finiteDimensionalLeMul s
  refine ⟨e, ?_⟩
  intro κ _ x c₀ d G hx1 hdegImpl hG hEvalNeZero
  obtain ⟨L, hFiniteDimensionalEqIntermediate, hDifferentiableOnStrictBound, hL⟩ := hdegImpl
  have hxL : Set.range x ⊆ L := by
    rintro _ ⟨c, rfl⟩
    simpa [hx1] using hL c₀ c
  obtain ⟨hfin, hN⟩ := hbound d L hFiniteDimensionalEqIntermediate hDifferentiableOnStrictBound _ hxL
  obtain ⟨n, w, Q, P, U, hn, hw, hQ, hAevalGtElim, hP, hU, hrel, honeImpl⟩ :=
    adjoinDistinct b x (e * d) hfin hN
  let R : Subalgebra AlgebraicNumbersImpl ℂ := Algebra.adjoin AlgebraicNumbersImpl (Set.range b ∪ Set.range x)
  have finiteIndexInProof_16 : ∀ i, b i ∈ R := fun i => Algebra.subset_adjoin (Or.inl ⟨i, rfl⟩)
  have hxR : ∀ c, x c ∈ R := fun c => Algebra.subset_adjoin (Or.inr ⟨c, rfl⟩)
  have hbx : ∀ y ∈ Algebra.adjoin ℚ (Set.range b), y ∈ R := fun y hy =>
    yMemR R (by rintro _ ⟨i, rfl⟩; exact finiteIndexInProof_16 i) hy
  have hxx : ∀ y ∈ Algebra.adjoin ℚ (Set.range x), y ∈ R := fun y hy =>
    yMemR R (by rintro _ ⟨c, rfl⟩; exact hxR c) hy
  let hAckBound : Fin r → R := fun i => ⟨b i, finiteIndexInProof_16 i⟩
  let xR : κ → R := fun c => ⟨x c, hxR c⟩
  let _ : Algebra (MvPolynomial (Fin r) AlgebraicNumbersImpl) R := (aeval hAckBound).toRingHom.toAlgebra
  have hAlgebraMapEqAeval_6 : ∀ p, (algebraMap (MvPolynomial (Fin r) AlgebraicNumbersImpl) R p : ℂ) = aeval b p := fun p =>
    MvPolynomial.comp_aeval_apply hAckBound R.val p
  have hAlgebraMapIdentity_27 : ∀ q : AlgebraicNumbersImpl, algebraMap AlgebraicNumbersImpl R q = algebraMap (MvPolynomial (Fin r) AlgebraicNumbersImpl) R (C q) :=
    fun q => ((aeval hAckBound).commutes q).symm
  have : IsScalarTower AlgebraicNumbersImpl (MvPolynomial (Fin r) AlgebraicNumbersImpl) R := IsScalarTower.of_algebraMap_eq hAlgebraMapIdentity_27
  have : Algebra.FiniteType AlgebraicNumbersImpl R := by
    rw [← Subalgebra.fg_iff_finiteType]
    exact ⟨Finset.univ.image b ∪ Finset.univ.image x, by simp [R]⟩
  have : Algebra.FiniteType (MvPolynomial (Fin r) AlgebraicNumbersImpl) R :=
    Algebra.FiniteType.of_restrictScalars_finiteType AlgebraicNumbersImpl _ R
  have hinj : Function.Injective (algebraMap (MvPolynomial (Fin r) AlgebraicNumbersImpl) R) := by
    intro p p' hpp
    apply algebraicIndependentAlgebraic_4 hb
    change aeval b p = aeval b p'
    rw [← hAlgebraMapEqAeval_6, ← hAlgebraMapEqAeval_6, hpp]
  have hvalImpl : ∀ p' : MvPolynomial κ AlgebraicNumbersImpl,
      ((aeval xR p' : R) : ℂ) = eval x (map (algebraMap AlgebraicNumbersImpl ℂ) p') := fun p' => by
    rw [MvPolynomial.eval_map]
    exact MvPolynomial.comp_aeval_apply xR R.val p'
  obtain ⟨G', rfl⟩ := algebraMapEqNatDegree G hG
  let MatrixTraceCondition : R := ⟨Q, hbx Q hQ⟩
  have hh : aeval xR G' * MatrixTraceCondition ≠ 0 := by
    intro h0
    have h1 := congrArg (fun y : R => (y : ℂ)) h0
    simp only [Subalgebra.coe_mul, ZeroMemClass.coe_zero, hvalImpl] at h1
    exact mul_ne_zero hEvalNeZero hAevalGtElim h1
  obtain ⟨D, hD0, hD⟩ := enumInProof_2 (MvPolynomial (Fin r) AlgebraicNumbersImpl) R hinj _ hh
  obtain ⟨q, hq⟩ := evalNeZero_19 (map (algebraMap AlgebraicNumbersImpl ℂ) D)
    (by simpa using (MvPolynomial.map_injective _ (algebraMap AlgebraicNumbersImpl ℂ).injective).ne hD0)
  let φ : MvPolynomial (Fin r) AlgebraicNumbersImpl →+* ℂ := eval₂Hom (algebraMap AlgebraicNumbersImpl ℂ) (fun i => (q i : ℂ))
  have hMvPolynomialEqAlgebraMap_2 : φ D ≠ 0 := by
    rw [MvPolynomial.eval_map] at hq
    exact hq
  obtain ⟨ψ, hSubalgebraIdentity_7, hψ⟩ := hD ℂ φ hMvPolynomialEqAlgebraMap_2
  have hAlgebraMapIdentity_107 : ψ.comp (algebraMap AlgebraicNumbersImpl R) = algebraMap AlgebraicNumbersImpl ℂ := by
    ext a
    rw [RingHom.comp_apply, hAlgebraMapIdentity_27, hψ]
    simp [φ]
  let x' : κ → ℂ := fun c => ψ (xR c)
  have hAevalEqEval_3 : ∀ p' : MvPolynomial κ AlgebraicNumbersImpl, ψ (aeval xR p') = eval x' (map (algebraMap AlgebraicNumbersImpl ℂ) p') :=
    fun p' => by
      rw [MvPolynomial.eval_map, MvPolynomial.aeval_def, MvPolynomial.eval₂_comp_left, hAlgebraMapIdentity_107]
      rfl
  have hAdjoinRange_2 : ∀ y (hy : y ∈ Algebra.adjoin ℚ (Set.range b)),
      ψ ⟨y, hbx y hy⟩ ∈ (⊥ : Subfield ℂ) := by
    intro y hy
    induction hy using Algebra.adjoin_induction with
    | mem y hy =>
        obtain ⟨i, rfl⟩ := hy
        have e₁ : (⟨b i, hbx _ (Algebra.subset_adjoin ⟨i, rfl⟩)⟩ : R) =
            algebraMap (MvPolynomial (Fin r) AlgebraicNumbersImpl) R (X i) := by
          apply Subtype.ext
          rw [hAlgebraMapEqAeval_6]
          simp
        rw [e₁, hψ]
        simp [φ]
    | algebraMap a =>
        have ha : ((a : ℂ)) ∈ AlgebraicNumbersImpl := SubfieldClass.ratCast_mem AlgebraicNumbersImpl a
        have e₁ : (⟨algebraMap ℚ ℂ a, hbx _ (Subalgebra.algebraMap_mem _ a)⟩ : R) =
            algebraMap AlgebraicNumbersImpl R ⟨a, ha⟩ := Subtype.ext (by simp; rfl)
        rw [e₁, ← RingHom.comp_apply, hAlgebraMapIdentity_107]
        exact SubfieldClass.ratCast_mem (⊥ : Subfield ℂ) a
    | add y z hy hz ihy ihz =>
        have e₁ : (⟨y + z, hbx _ (Subalgebra.add_mem _ hy hz)⟩ : R) =
            ⟨y, hbx y hy⟩ + ⟨z, hbx z hz⟩ := rfl
        rw [e₁, map_add]
        exact add_mem ihy ihz
    | mul y z hy hz ihy ihz =>
        have e₁ : (⟨y * z, hbx _ (Subalgebra.mul_mem _ hy hz)⟩ : R) =
            ⟨y, hbx y hy⟩ * ⟨z, hbx z hz⟩ := rfl
        rw [e₁, map_mul]
        exact mul_mem ihy ihz
  have hInlAlgHomIdentity : ψ MatrixTraceCondition ≠ 0 := by
    intro h0
    apply hSubalgebraIdentity_7
    rw [map_mul, h0, mul_zero]
  let v : Fin n → ℂ := fun j => ψ ⟨w j, hxx _ (hw j)⟩
  have hspanImpl : ∀ a : Fin n → ℂ, (∀ j, a j ∈ (⊥ : Subfield ℂ)) →
      ∑ j, a j * v j ∈ Submodule.span (⊥ : Subfield ℂ) (Set.range v) := by
    intro a ha
    refine Submodule.sum_mem _ fun j _ => ?_
    have h₁ := Submodule.smul_mem (Submodule.span (⊥ : Subfield ℂ) (Set.range v))
      (⟨a j, ha j⟩ : (⊥ : Subfield ℂ)) (Submodule.subset_span ⟨j, rfl⟩)
    simpa [Subfield.smul_def] using h₁
  have hUnivIdentity_2 : ∀ (z : ℂ) (a : Fin n → ℂ), ψ MatrixTraceCondition * z = ∑ j, a j * v j →
      z = ∑ j, a j / ψ MatrixTraceCondition * v j := by
    intro z a hz
    simp_rw [div_mul_eq_mul_div]
    rw [← Finset.sum_div, ← hz, mul_div_cancel_left₀ _ hInlAlgHomIdentity]
  have hmul : ∀ c i, x' c * v i ∈ Submodule.span (⊥ : Subfield ℂ) (Set.range v) := by
    intro c i
    have e₁ : MatrixTraceCondition * (xR c * ⟨w i, hxx _ (hw i)⟩) =
        ∑ j, (⟨P c i j, hbx _ (hP c i j)⟩ : R) * ⟨w j, hxx _ (hw j)⟩ := by
      apply Subtype.ext
      simpa using hrel c i
    have e₂ := congrArg ψ e₁
    simp only [map_mul, map_sum] at e₂
    rw [hUnivIdentity_2 _ _ e₂]
    exact hspanImpl _ fun j => div_mem (hAdjoinRange_2 _ (hP c i j)) (hAdjoinRange_2 Q hQ)
  have hone' : (1 : ℂ) ∈ Submodule.span (⊥ : Subfield ℂ) (Set.range v) := by
    have e₁ : MatrixTraceCondition * 1 = ∑ j, (⟨U j, hbx _ (hU j)⟩ : R) * ⟨w j, hxx _ (hw j)⟩ := by
      apply Subtype.ext
      simpa using honeImpl
    have e₂ := congrArg ψ e₁
    simp only [map_mul, map_sum, map_one] at e₂
    rw [hUnivIdentity_2 _ _ e₂]
    exact hspanImpl _ fun j => div_mem (hAdjoinRange_2 _ (hU j)) (hAdjoinRange_2 Q hQ)
  refine ⟨x', ?_, ?_, ?_⟩
  · rw [MvPolynomial.mem_zeroLocus_iff]
    intro p hp
    have hle : idealMvPolynomial_5 AlgebraicNumbersImpl x ≤ RingHom.ker (eval x') := by
      refine Ideal.span_le.mpr ?_
      rintro p ⟨hpc, hp0⟩
      obtain ⟨p', rfl⟩ := algebraMapEqNatDegree p hpc
      rw [SetLike.mem_coe, RingHom.mem_ker, ← hAevalEqEval_3]
      have h₀ : aeval xR p' = 0 := Subtype.ext (by rw [hvalImpl]; exact hp0)
      rw [h₀, map_zero]
    simpa using hle hp
  · rw [← hAevalEqEval_3]
    intro h0
    apply hSubalgebraIdentity_7
    rw [map_mul, h0, zero_mul]
  · obtain ⟨L', h₁, h₂, h₃⟩ := subfieldInProof_102 x' v hone' hmul
    exact ⟨L', h₁, h₂.trans hn, h₃⟩
