import P.DiophantineApplications.PolynomialValueRadicals.SmoothCondition

noncomputable section

namespace Arithmetic.LevelSeven.ExplicitInequalitiesImpl

open Arithmetic.FourTermSeventhPowers Arithmetic.PadicValuationGraphs
open Classical MvPolynomial IntermediateField NumberField Height Module

namespace valuationIdentity_6

theorem algebraMapEqX_14 (K L : Type) [Field K] [IsAlgClosed K] [Field L] [Algebra K L] (x : L)
    (hx : IsAlgebraic K x) : ∃ c : K, algebraMap K L c = x := by
  have hi : IsIntegral K x := hx.isIntegral
  have hd : (minpoly K x).degree = 1 :=
    IsAlgClosed.degree_eq_one_of_irreducible K (minpoly.irreducible hi)
  have hn : (minpoly K x).natDegree = 1 := Polynomial.natDegree_eq_of_degree_eq_some hd
  obtain ⟨c, hc⟩ := minpoly.natDegree_eq_one_iff.mp hn
  exact ⟨c, hc⟩

theorem toAlgHomInjective (K F L : Type) [Field K] [IsAlgClosed K] [Field F] [Field L] [Algebra K F]
    [Algebra F L] [Algebra K L] [IsScalarTower K F L] [FiniteDimensional F L] (hF : IsCurveFunctionField K F) :
    IsCurveFunctionField K L := by
  refine ⟨?_, fun x hx => algebraMapEqX_14 K L x hx⟩
  obtain ⟨⟨t, htrImpl, hfin⟩, -⟩ := hF
  set φ : F →ₐ[K] L := IsScalarTower.toAlgHom K F L with hφ
  have hinj : Function.Injective (algebraMap F L) := (algebraMap F L).injective
  refine ⟨algebraMap F L t, (transcendental_algebraMap_iff hinj).mpr htrImpl, ?_⟩
  have hmapImpl : IntermediateField.map φ K⟮t⟯ = K⟮algebraMap F L t⟯ := by
    rw [IntermediateField.adjoin_map, Set.image_singleton]
    rfl
  have hmem : ∀ y : K⟮t⟯, φ (y : F) ∈ K⟮algebraMap F L t⟯ := by
    intro y
    rw [← hmapImpl]
    exact (IntermediateField.mem_map _).mpr ⟨y, y.2, rfl⟩
  let e : K⟮t⟯ →+* K⟮algebraMap F L t⟯ :=
    { toFun := fun y => ⟨φ (y : F), hmem y⟩
      map_one' := by ext; simp
      map_mul' := fun y z => by ext; simp
      map_zero' := by ext; simp
      map_add' := fun y z => by ext; simp }
  let _ : Algebra K⟮t⟯ K⟮algebraMap F L t⟯ := e.toAlgebra
  have _ : IsScalarTower K⟮t⟯ K⟮algebraMap F L t⟯ L :=
    IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have _ : Module.Finite K⟮t⟯ L := Module.Finite.trans F L
  exact Module.Finite.of_restrictScalars_finite K⟮t⟯ K⟮algebraMap F L t⟯ L

theorem finiteDimensionalEqAlgebraMap (K F : Type) [Field K] [IsAlgClosed K] [Field F] [Algebra K F] (hF : IsCurveFunctionField K F)
    (w : Fin 4 → F) :
    ∃ (L : Type) (_ : Field L) (_ : Algebra F L) (_ : Algebra K L) (_ : IsScalarTower K F L) (a : Fin 4 → L),
      FiniteDimensional F L ∧ Algebra.adjoin F (Set.range a) = ⊤ ∧ (∀ i, a i ^ 8 = algebraMap F L (w i)) ∧
        IsCurveFunctionField K L := by
  classical
  have hr : ∀ i, ∃ z : AlgebraicClosure F, z ^ 8 = algebraMap F (AlgebraicClosure F) (w i) :=
    fun i => IsAlgClosed.exists_pow_nat_eq _ (by norm_num)
  choose r hr using hr
  let E : IntermediateField F (AlgebraicClosure F) := IntermediateField.adjoin F (Set.range r)
  have hint : ∀ x ∈ Set.range r, IsIntegral F x := fun x _ => Algebra.IsIntegral.isIntegral x
  have : FiniteDimensional F E := IntermediateField.finiteDimensional_adjoin hint
  let a : Fin 4 → E := fun i => ⟨r i, IntermediateField.subset_adjoin F _ ⟨i, rfl⟩⟩
  refine ⟨E, inferInstance, inferInstance, inferInstance, inferInstance, a, inferInstance, ?_,
    fun i => Subtype.ext (hr i), toAlgHomInjective K F E hF⟩
  apply Subalgebra.map_injective (f := E.val) Subtype.val_injective
  rw [AlgHom.map_adjoin, ← Set.range_comp, Algebra.map_top, IntermediateField.range_val]
  have hra : (E.val ∘ a) = r := rfl
  rw [hra]
  exact (IntermediateField.adjoin_toSubalgebra_of_isAlgebraic
    (fun x hx => (hint x hx).isAlgebraic)).symm

theorem algebraMapEqOne_21 {K F : Type} [Field K] [Field F] [Algebra K F] {v : Valuation F Γ}
    (hvImpl : PlaceImpl K v) (c : K) (hc : c ≠ 0) : v (algebraMap K F c) = 1 := by
  have h0 : v (algebraMap K F c) ≠ 0 := by
    rw [Ne, Valuation.zero_iff, map_eq_zero_iff _ (algebraMap K F).injective]
    exact hc
  obtain ⟨x, hx⟩ := WithZero.ne_zero_iff_exists.mp h0
  have hl := hvImpl.1 (algebraMap K F c)
  have ho := hvImpl.2 c
  rw [← hx] at hl ho ⊢
  simp only [logLeNatAbs, primrecSucc, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe] at hl ho
  rw [← WithZero.coe_one, WithZero.coe_inj]
  apply Multiplicative.toAdd.injective
  apply ofLex.injective
  ext
  · simpa using hl
  · simpa using ho

theorem sDistinct_9 {F : Type} [Field F] {v : Valuation F Γ} (ht : ∃ t, primrecSucc (v t) ≠ 0) :
    ∃ s : F, s ≠ 0 ∧ v s < 1 := by
  obtain ⟨t, ht⟩ := ht
  have ht0Impl : t ≠ 0 := by
    rintro rfl
    simp [primrecSucc] at ht
  have h1 : v t ≠ 1 := by
    intro h
    rw [h] at ht
    simp [primrecSucc] at ht
    exact ht rfl
  rcases lt_or_gt_of_ne h1 with h | h
  · exact ⟨t, ht0Impl, h⟩
  · refine ⟨t⁻¹, inv_ne_zero ht0Impl, ?_⟩
    rw [map_inv₀]
    exact inv_lt_one_of_one_lt₀ h

theorem trdegEqOne_4 {K F : Type} [Field K] [Field F] [Algebra K F] (hF : IsCurveFunctionField K F) :
    Algebra.trdeg K F = 1 := by
  obtain ⟨⟨t0, htrImpl, hfin⟩, -⟩ := hF
  have hind : AlgebraicIndependent K (fun _ : Unit => t0) :=
    algebraicIndependent_unique_type_iff.mpr htrImpl
  have halg : Algebra.IsAlgebraic (Algebra.adjoin K (Set.range fun _ : Unit => t0)) F := by
    rw [Set.range_const, ← IntermediateField.isAlgebraic_adjoin_iff_top]
    exact Algebra.IsAlgebraic.of_finite _ _
  have hb := hind.isTranscendenceBasis_iff_isAlgebraic.mpr halg
  have := hb.cardinalMk_eq_trdeg
  simpa using this.symm

theorem oneBound_432 {K F : Type} [Field K] [Field F] [Algebra K F] {v : Valuation F Γ}
    (hvImpl : PlaceImpl K v) (g : F) (hg : v g ≤ 1) (x : F)
    (hx : x ∈ Algebra.adjoin K (Set.range fun _ : Unit => g)) : v x ≤ 1 := by
  induction hx using Algebra.adjoin_induction with
  | mem x h =>
    obtain ⟨_, rfl⟩ := h
    exact hg
  | algebraMap c =>
    by_cases hc : c = 0
    · simp [hc]
    · exact (algebraMapEqOne_21 hvImpl c hc).le
  | add x y _ _ hx hy => exact (v.map_add x y).trans (max_le hx hy)
  | mul x y _ _ hx hy =>
    rw [map_mul]
    exact mul_le_one' hx hy

theorem polynomialLeOne_2 {K F : Type} [Field K] [Field F] [Algebra K F] {v : Valuation F Γ}
    (hvImpl : PlaceImpl K v) (g : F) (hg : v g ≤ 1) (s : F) (hs : v s ≤ 1)
    (r : Polynomial (Algebra.adjoin K (Set.range fun _ : Unit => g))) :
    v (Polynomial.aeval s r) ≤ 1 := by
  rw [Polynomial.aeval_eq_sum_range]
  apply v.map_sum_le
  intro i _
  rw [Algebra.smul_def, map_mul, map_pow]
  exact mul_le_one' (oneBound_432 hvImpl g hg _ (r.coeff i).2) (pow_le_one' hs i)

theorem algebraMapLtOne_37 (K F : Type) [Field K] [IsAlgClosed K] [Field F] [Algebra K F] (hF : IsCurveFunctionField K F)
    (v : Valuation F Γ) (hvImpl : PlaceImpl K v) (ht : ∃ t, primrecSucc (v t) ≠ 0) (g : F) (hg : v g ≤ 1) :
    ∃ c : K, v (g - algebraMap K F c) < 1 := by
  classical
  by_cases hgt : Transcendental K g
  swap
  · obtain ⟨c, hc⟩ := hF.2 g (not_not.mp hgt)
    exact ⟨c, by simp [hc]⟩
  obtain ⟨s, hs0, hs⟩ := sDistinct_9 ht
  have hind : AlgebraicIndependent K (fun _ : Unit => g) :=
    algebraicIndependent_unique_type_iff.mpr hgt
  have hb : IsTranscendenceBasis K (fun _ : Unit => g) :=
    hind.isTranscendenceBasis_of_trdeg_le_of_finite (by rw [trdegEqOne_4 hF]; simp)
  have := hb.isAlgebraic
  obtain ⟨p, hp, hps⟩ :=
    Algebra.IsAlgebraic.isAlgebraic (R := Algebra.adjoin K (Set.range fun _ : Unit => g)) s
  obtain ⟨q, hpq, hq⟩ := Polynomial.exists_eq_pow_rootMultiplicity_mul_and_not_dvd p hp 0
  simp only [map_zero, sub_zero] at hpq hq
  rw [Polynomial.X_dvd_iff] at hq
  have hqs : Polynomial.aeval s q = 0 := by
    rw [hpq, map_mul, map_pow, Polynomial.aeval_X] at hps
    exact (mul_eq_zero.mp hps).resolve_left (pow_ne_zero _ hs0)
  have hsplit := Polynomial.divX_mul_X_add q
  have hc0 : ((q.coeff 0 : Algebra.adjoin K (Set.range fun _ : Unit => g)) : F) =
      -(Polynomial.aeval s q.divX * s) := by
    have := congrArg (Polynomial.aeval s) hsplit
    rw [hqs, map_add, map_mul, Polynomial.aeval_X, Polynomial.aeval_C] at this
    rw [eq_neg_iff_add_eq_zero, add_comm]
    simpa using this
  have hv0Impl : v ((q.coeff 0 : Algebra.adjoin K (Set.range fun _ : Unit => g)) : F) < 1 := by
    rw [hc0, Valuation.map_neg, map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_left' (polynomialLeOne_2 hvImpl g hg s hs.le _)) hs
  have hmem : ((q.coeff 0 : Algebra.adjoin K (Set.range fun _ : Unit => g)) : F) ∈
      Algebra.adjoin K {g} := by simpa [Set.range_const] using (q.coeff 0).2
  rw [Algebra.adjoin_singleton_eq_range_aeval] at hmem
  obtain ⟨R, hR⟩ := hmem
  have hR' : Polynomial.aeval g R =
      ((q.coeff 0 : Algebra.adjoin K (Set.range fun _ : Unit => g)) : F) := hR
  have hspImpl := (IsAlgClosed.splits R).eq_prod_roots
  have hvalImpl := congrArg (fun P => v (Polynomial.aeval g P)) hspImpl
  rw [map_mul, Polynomial.aeval_C, map_multiset_prod, Multiset.map_map, map_mul,
    map_multiset_prod, Multiset.map_map] at hvalImpl
  by_contra hno
  simp only [not_exists, not_lt] at hno
  have hlc : R.leadingCoeff ≠ 0 := by
    intro h0
    rw [Polynomial.leadingCoeff_eq_zero] at h0
    rw [h0, map_zero] at hR'
    apply hq
    ext
    simpa using hR'.symm
  have hgeImpl : 1 ≤ v (Polynomial.aeval g R) := by
    rw [hvalImpl, algebraMapEqOne_21 hvImpl _ hlc, one_mul]
    apply Multiset.one_le_prod_map
    intro a _
    simpa using hno a
  rw [hR'] at hgeImpl
  exact absurd hv0Impl (not_lt.mpr hgeImpl)

def multiplicativeOfAdd (a : ℤ) : Γ :=
  ((Multiplicative.ofAdd (toLex ((0 : ℝ), a)) : Multiplicative (ℝ ×ₗ ℤ)) : Γ)

theorem oneIdentity_349 : multiplicativeOfAdd 0 = 1 := by
  rfl

theorem mulEqAdd_163 (a b : ℤ) : multiplicativeOfAdd a * multiplicativeOfAdd b = multiplicativeOfAdd (a + b) := by
  unfold multiplicativeOfAdd
  rw [← WithZero.coe_mul, ← ofAdd_add]
  congr 2
  rw [← toLex_add, Prod.mk_add_mk, add_zero]

theorem iffUnfoldWithZero_12 (a b : ℤ) : multiplicativeOfAdd a ≤ multiplicativeOfAdd b ↔ a ≤ b := by
  unfold multiplicativeOfAdd
  rw [WithZero.coe_le_coe, Multiplicative.ofAdd_le, Prod.Lex.toLex_le_toLex]
  simp

theorem primrecSuccIdentity_182 (a : ℤ) : primrecSucc (multiplicativeOfAdd a) = -a := by
  unfold primrecSucc multiplicativeOfAdd
  rw [dif_neg WithZero.coe_ne_zero, WithZero.unzero_coe]
  simp

theorem valueEqZero_922 (a : ℤ) : logLeNatAbs (multiplicativeOfAdd a) = 0 := by
  unfold logLeNatAbs multiplicativeOfAdd
  rw [dif_neg WithZero.coe_ne_zero, WithZero.unzero_coe]
  simp

theorem primrecSuccIdentity_165 {F : Type} [Field F] (v : Valuation F Γ) (hvImpl : ∀ g, logLeNatAbs (v g) = 0) (g : F)
    (hg : g ≠ 0) : v g = multiplicativeOfAdd (-primrecSucc (v g)) := by
  obtain ⟨x, hx⟩ := WithZero.ne_zero_iff_exists.mp ((Valuation.ne_zero_iff v).mpr hg)
  have h1 := hvImpl g
  rw [← hx] at h1 ⊢
  obtain ⟨r, m, rfl⟩ : ∃ (r : ℝ) (m : ℤ), x = Multiplicative.ofAdd (toLex (r, m)) :=
    ⟨(ofLex (Multiplicative.toAdd x)).1, (ofLex (Multiplicative.toAdd x)).2, by simp⟩
  unfold logLeNatAbs at h1
  rw [dif_neg WithZero.coe_ne_zero, WithZero.unzero_coe] at h1
  simp only [toAdd_ofAdd, ofLex_toLex] at h1
  subst h1
  unfold primrecSucc
  rw [dif_neg WithZero.coe_ne_zero, WithZero.unzero_coe]
  simp [multiplicativeOfAdd]

theorem primrecSuccIdentity_46 {F : Type} [Field F] (v : Valuation F Γ) (hvImpl : ∀ g, logLeNatAbs (v g) = 0)
    (g h : F) (hg : g ≠ 0) (hh : h ≠ 0) : primrecSucc (v (g * h)) = primrecSucc (v g) + primrecSucc (v h) := by
  rw [map_mul]
  conv_lhs => rw [primrecSuccIdentity_165 v hvImpl g hg, primrecSuccIdentity_165 v hvImpl h hh]
  rw [mulEqAdd_163, primrecSuccIdentity_182]
  ring

theorem primrecSuccEqZero_113 {F : Type} [Field F] (v : Valuation F Γ) : primrecSucc (v 1) = 0 := by
  rw [map_one, ← oneIdentity_349, primrecSuccIdentity_182, neg_zero]

theorem primrecSuccEqZero_33 : primrecSucc (0 : Γ) = 0 := by
  unfold primrecSucc
  rw [dif_pos rfl]

def valuationInProof_52 {F : Type} [Field F] (v : Valuation F Γ) (n : ℤ) (hvImpl : ∀ g, logLeNatAbs (v g) = 0)
    (hn : 0 < n) (hd : ∀ g, n ∣ primrecSucc (v g)) : Valuation F Γ where
  toFun g := if g = 0 then 0 else multiplicativeOfAdd (-(primrecSucc (v g) / n))
  map_zero' := if_pos rfl
  map_one' := by
    rw [if_neg one_ne_zero, primrecSuccEqZero_113, Int.zero_ediv, neg_zero, oneIdentity_349]
  map_mul' g h := by
    by_cases hg : g = 0
    · simp [hg]
    by_cases hh : h = 0
    · simp [hh]
    rw [if_neg hg, if_neg hh, if_neg (mul_ne_zero hg hh), mulEqAdd_163,
      primrecSuccIdentity_46 v hvImpl g h hg hh, Int.add_ediv_of_dvd_left (hd g), neg_add]
  map_add_le_max' g h := by
    by_cases hgh : g + h = 0
    · rw [if_pos hgh]
      exact zero_le'
    by_cases hg : g = 0
    · simp [hg]
    by_cases hh : h = 0
    · simp [hh]
    rw [if_neg hgh, if_neg hg, if_neg hh]
    rcases le_max_iff.mp (v.map_add g h) with h1 | h1
    · apply le_max_of_le_left
      rw [primrecSuccIdentity_165 v hvImpl (g + h) hgh] at h1
      rw [primrecSuccIdentity_165 v hvImpl g hg, iffUnfoldWithZero_12] at h1
      rw [iffUnfoldWithZero_12, neg_le_neg_iff]
      exact Int.ediv_le_ediv hn (by omega)
    · apply le_max_of_le_right
      rw [primrecSuccIdentity_165 v hvImpl (g + h) hgh] at h1
      rw [primrecSuccIdentity_165 v hvImpl h hh, iffUnfoldWithZero_12] at h1
      rw [iffUnfoldWithZero_12, neg_le_neg_iff]
      exact Int.ediv_le_ediv hn (by omega)

theorem valuationEqPrimrecSucc {F : Type} [Field F] (v : Valuation F Γ) (n : ℤ)
    (hvImpl : ∀ g, logLeNatAbs (v g) = 0) (hn : 0 < n) (hd : ∀ g, n ∣ primrecSucc (v g)) (g : F) :
    valuationInProof_52 v n hvImpl hn hd g = if g = 0 then 0 else multiplicativeOfAdd (-(primrecSucc (v g) / n)) := rfl

theorem placeIff_6 (K F : Type) [Field K] [Field F] [Algebra K F] (v : Valuation F Γ) (hvImpl : PlaceImpl K v)
    (ht : ∃ t, primrecSucc (v t) ≠ 0) :
    ∃ v' : Valuation F Γ, PlaceImpl K v' ∧ (∃ t, primrecSucc (v' t) = 1) ∧ ∀ g, v' g ≤ 1 ↔ v g ≤ 1 := by
  obtain ⟨t, ht⟩ := ht
  have hv1 := hvImpl.1
  let H : AddSubgroup ℤ :=
    { carrier := {m | ∃ g : F, g ≠ 0 ∧ primrecSucc (v g) = m}
      zero_mem' := ⟨1, one_ne_zero, primrecSuccEqZero_113 v⟩
      add_mem' := by
        rintro _ _ ⟨g, hg, rfl⟩ ⟨h, hh, rfl⟩
        exact ⟨g * h, mul_ne_zero hg hh, primrecSuccIdentity_46 v hv1 g h hg hh⟩
      neg_mem' := by
        rintro _ ⟨g, hg, rfl⟩
        refine ⟨g⁻¹, inv_ne_zero hg, ?_⟩
        have := primrecSuccIdentity_46 v hv1 g g⁻¹ hg (inv_ne_zero hg)
        rw [mul_inv_cancel₀ hg, primrecSuccEqZero_113 v] at this
        omega }
  obtain ⟨a, ha⟩ := Int.subgroup_cyclic H
  have hmem : ∀ m, m ∈ H ↔ a ∣ m := fun m => by
    rw [ha, AddSubgroup.mem_closure_singleton]
    constructor
    · rintro ⟨k, rfl⟩
      exact ⟨k, by rw [smul_eq_mul, mul_comm]⟩
    · rintro ⟨k, rfl⟩
      exact ⟨k, by rw [smul_eq_mul, mul_comm]⟩
  have ht0Impl : t ≠ 0 := by
    rintro rfl
    apply ht
    rw [map_zero, primrecSuccEqZero_33]
  have hBB : primrecSucc (v t) ∈ H := ⟨t, ht0Impl, rfl⟩
  have ha0 : a ≠ 0 := by
    rintro rfl
    exact ht (zero_dvd_iff.mp ((hmem _).mp hBB))
  have hn : 0 < |a| := abs_pos.mpr ha0
  have hd : ∀ g, |a| ∣ primrecSucc (v g) := by
    intro g
    by_cases hg : g = 0
    · rw [hg, map_zero, primrecSuccEqZero_33]
      exact dvd_zero _
    · exact (abs_dvd _ _).mpr ((hmem _).mp ⟨g, hg, rfl⟩)
  have hHBound : |a| ∈ H := by
    rcases abs_choice a with h | h <;> rw [h]
    · exact (hmem _).mpr dvd_rfl
    · exact (hmem _).mpr (dvd_neg.mpr dvd_rfl)
  obtain ⟨g0Impl, hg0, hDivNeZeroDistinct⟩ := hHBound
  refine ⟨valuationInProof_52 v |a| hv1 hn hd, ⟨?_, ?_⟩, ⟨g0Impl, ?_⟩, ?_⟩
  · intro g
    rw [valuationEqPrimrecSucc]
    split_ifs
    · unfold logLeNatAbs
      rw [dif_pos rfl]
    · exact valueEqZero_922 _
  · intro c
    rw [valuationEqPrimrecSucc]
    split_ifs
    · exact primrecSuccEqZero_33
    · rw [primrecSuccIdentity_182, neg_neg, hvImpl.2 c, Int.zero_ediv]
  · rw [valuationEqPrimrecSucc, if_neg hg0, primrecSuccIdentity_182, neg_neg, hDivNeZeroDistinct,
      Int.ediv_self (ne_of_gt hn)]
  · intro g
    rw [valuationEqPrimrecSucc]
    split_ifs with hg
    · simp [hg]
    · conv_rhs => rw [primrecSuccIdentity_165 v hv1 g hg]
      rw [← oneIdentity_349, iffUnfoldWithZero_12, iffUnfoldWithZero_12, neg_nonpos, neg_nonpos,
        Int.ediv_nonneg_iff_of_pos hn]

theorem idealEqAlgebraMap_3 (K F L : Type) [Field K] [Field F] [Field L] [Algebra K F] [Algebra F L] [Algebra K L] [IsScalarTower K F L] [CharZero K] [FiniteDimensional F L] (D : Derivation K F F) :
    ∃ idealInProof_7 : Derivation K L L, ∀ g, idealInProof_7 (algebraMap F L g) = algebraMap F L (D g) := by
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  have : Algebra.IsSeparable F L := inferInstance
  have : Algebra.FormallyEtale F L := Algebra.FormallyEtale.of_isSeparable F L
  let φ : Ω[F⁄K] →ₗ[F] L := (Algebra.linearMap F L).comp D.liftKaehlerDifferential
  let ψ : Ω[L⁄K] →ₗ[L] L := (φ.liftBaseChange L).comp
    (KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale K F L).symm.toLinearMap
  refine ⟨ψ.compDer (KaehlerDifferential.D K L), fun g => ?_⟩
  simp [ψ, φ, KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale_symm_D_algebraMap]

def intermediateFieldInProof_129 (K L : Type) [Field K] [Field L] [Algebra K L] (D : Derivation K L L) :
    IntermediateField K L where
  carrier := {x | D x = 0}
  mul_mem' {a b} ha hb := by
    simp only [Set.mem_ofPred_eq] at ha hb ⊢
    rw [Derivation.leibniz, ha, hb, smul_zero, smul_zero, add_zero]
  one_mem' := by simp
  add_mem' {a b} ha hb := by
    simp only [Set.mem_ofPred_eq] at ha hb ⊢
    rw [map_add, ha, hb, add_zero]
  zero_mem' := by simp
  algebraMap_mem' c := by simp
  inv_mem' a ha := by
    simp only [Set.mem_ofPred_eq] at ha ⊢
    rw [Derivation.leibniz_inv, ha, smul_zero]

def derivationInProof_86 (K L : Type) [Field K] [Field L] [Algebra K L] (D : Derivation K L L)
    (S : IntermediateField K L) (hS : ∀ s ∈ S, D s = 0) : Derivation S L L :=
  Derivation.mk'
    { toFun := D
      map_add' := D.map_add
      map_smul' := fun m x => by
        rw [RingHom.id_apply, Algebra.smul_def, Algebra.smul_def, D.leibniz,
          IntermediateField.algebraMap_apply, hS m m.2, smul_zero, add_zero, smul_eq_mul] }
    (fun a b => D.leibniz a b)

theorem valueEqZero_908 (K L : Type) [Field K] [Field L] [Algebra K L] [CharZero K]
    (D : Derivation K L L) (S : IntermediateField K L) (hS : ∀ s ∈ S, D s = 0) (x : L)
    (hx : IsIntegral S x) : D x = 0 := by
  have : CharZero L := charZero_of_injective_algebraMap (algebraMap K L).injective
  have : CharZero S := charZero_of_injective_algebraMap (algebraMap K S).injective
  have h0 := (derivationInProof_86 K L D S hS).map_aeval (minpoly S x) x
  rw [minpoly.aeval, map_zero] at h0
  have hNeInProof := (minpoly.irreducible hx).separable.aeval_derivative_ne_zero (minpoly.aeval S x)
  rcases smul_eq_zero.mp h0.symm with h | h
  · exact absurd h hNeInProof
  · exact h

theorem algebraMapIdentity_446 (K F L : Type) [Field K] [Field F] [Field L] [Algebra K F] [Algebra F L]
    [Algebra K L] [IsScalarTower K F L] [CharZero K] [FiniteDimensional F L] (t : F)
    (ht : FiniteDimensional K⟮t⟯ F) (idealInProof_7 : Derivation K L L) (hDt : idealInProof_7 (algebraMap F L t) ≠ 0)
    (E : Derivation K L L) (x : L) :
    E x = E (algebraMap F L t) / idealInProof_7 (algebraMap F L t) * idealInProof_7 x := by
  set c := E (algebraMap F L t) / idealInProof_7 (algebraMap F L t)
  set D' : Derivation K L L := E - c • idealInProof_7 with hD'
  have hIdealIdentity_58 : ∀ y, D' y = E y - c * idealInProof_7 y := fun y => by
    rw [hD', Derivation.sub_apply, Derivation.smul_apply, smul_eq_mul]
  set S := intermediateFieldInProof_129 K L D'
  have hS : ∀ s ∈ S, D' s = 0 := fun s hs => hs
  have htS : t ∈ S.comap (IsScalarTower.toAlgHom K F L) := by
    show D' (algebraMap F L t) = 0
    rw [hIdealIdentity_58, div_mul_cancel₀ _ hDt, sub_self]
  have hle : K⟮t⟯ ≤ S.comap (IsScalarTower.toAlgHom K F L) :=
    IntermediateField.adjoin_simple_le_iff.mpr htS
  have hAevalGt_2 : ∀ y : K⟮t⟯, D' (algebraMap F L y) = 0 := fun y => hle y.2
  have hF : ∀ y : F, D' (algebraMap F L y) = 0 := by
    intro y
    have hy : IsIntegral K⟮t⟯ y := IsIntegral.of_finite _ _
    have hyS := IsIntegral.map_of_comp_eq
      (((algebraMap F L).comp (algebraMap K⟮t⟯ F)).codRestrict S fun z => hAevalGt_2 z)
      (algebraMap F L) (by ext; rfl) hy
    exact valueEqZero_908 K L D' S hS _ hyS
  have hxS := IsIntegral.map_of_comp_eq ((algebraMap F L).codRestrict S hF) (RingHom.id L)
    (by ext; rfl) (IsIntegral.of_finite F x)
  have := valueEqZero_908 K L D' S hS _ hxS
  rw [hIdealIdentity_58, RingHom.id_apply, sub_eq_zero] at this
  exact this

theorem valueEqZero_1271 (K F L : Type) [Field K] [Field F] [Field L] [Algebra K F] [Algebra F L] [Algebra K L] [IsScalarTower K F L] [CharZero K] [FiniteDimensional F L] (t : F) (ht : FiniteDimensional K⟮t⟯ F)
    (idealInProof_7 : Derivation K L L) (hDt : idealInProof_7 (algebraMap F L t) ≠ 0) (ω : Ω[L⁄K])
    (hω : idealInProof_7.liftKaehlerDifferential ω = 0) : ω = 0 := by
  by_contra hNeInProof
  obtain ⟨φ, hφ⟩ := Module.Projective.exists_dual_ne_zero L hNeInProof
  have hCompDerIdentity : φ = (φ.compDer (KaehlerDifferential.D K L) (algebraMap F L t) /
      idealInProof_7 (algebraMap F L t)) • idealInProof_7.liftKaehlerDifferential := by
    apply Derivation.liftKaehlerDifferential_unique
    ext x
    change φ (KaehlerDifferential.D K L x) = ((_ : L) • idealInProof_7.liftKaehlerDifferential)
      (KaehlerDifferential.D K L x)
    rw [LinearMap.smul_apply, Derivation.liftKaehlerDifferential_comp_D, smul_eq_mul]
    exact algebraMapIdentity_446 K F L t ht idealInProof_7 hDt (φ.compDer (KaehlerDifferential.D K L)) x
  apply hφ
  rw [hCompDerIdentity, LinearMap.smul_apply, hω, smul_zero]

theorem primrecSuccEqOfLex_3 (u : Multiplicative (ℝ ×ₗ ℤ)) :
    primrecSucc (u : Γ) = -(ofLex (Multiplicative.toAdd u)).2 := by
  simp [primrecSucc]

theorem ofLexIdentity_7 (u : Multiplicative (ℝ ×ₗ ℤ)) :
    logLeNatAbs (u : Γ) = (ofLex (Multiplicative.toAdd u)).1 := by
  simp [logLeNatAbs]

theorem primrecSuccIff_43 {γ δ : Γ} (hγ : γ ≠ 0) (hδ : δ ≠ 0) (hValueEqZero_58 : logLeNatAbs γ = 0) (hLogLePow_21 : logLeNatAbs δ = 0) :
    γ ≤ δ ↔ primrecSucc δ ≤ primrecSucc γ := by
  obtain ⟨u, rfl⟩ := WithZero.ne_zero_iff_exists.1 hγ
  obtain ⟨v, rfl⟩ := WithZero.ne_zero_iff_exists.1 hδ
  rw [ofLexIdentity_7] at hValueEqZero_58 hLogLePow_21
  rw [primrecSuccEqOfLex_3, primrecSuccEqOfLex_3, WithZero.coe_le_coe, ← Multiplicative.toAdd_le,
    Prod.Lex.le_iff, hValueEqZero_58, hLogLePow_21]
  constructor
  · rintro (h | ⟨-, h⟩)
    · exact absurd h (lt_irrefl _)
    · omega
  · intro h
    exact Or.inr ⟨rfl, by omega⟩

theorem primrecSuccIdentity_127 {γ δ : Γ} (hγ : γ ≠ 0) (hδ : δ ≠ 0) : primrecSucc (γ * δ) = primrecSucc γ + primrecSucc δ := by
  obtain ⟨u, rfl⟩ := WithZero.ne_zero_iff_exists.1 hγ
  obtain ⟨v, rfl⟩ := WithZero.ne_zero_iff_exists.1 hδ
  rw [← WithZero.coe_mul, primrecSuccEqOfLex_3, primrecSuccEqOfLex_3, primrecSuccEqOfLex_3, toAdd_mul]
  have : (ofLex (Multiplicative.toAdd u + Multiplicative.toAdd v)).2 =
      (ofLex (Multiplicative.toAdd u)).2 + (ofLex (Multiplicative.toAdd v)).2 := rfl
  rw [this]
  ring

theorem primrecSuccIdentity_180 : logLeNatAbs (1 : Γ) = 0 ∧ primrecSucc (1 : Γ) = 0 := by
  rw [← WithZero.coe_one, ofLexIdentity_7, primrecSuccEqOfLex_3, toAdd_one]
  exact ⟨rfl, rfl⟩

theorem primrecSuccIdentity_218 {γ : Γ} (hγ : γ ≠ 0) (n : ℕ) : primrecSucc (γ ^ n) = n * primrecSucc γ := by
  induction n with
  | zero => rw [pow_zero, primrecSuccIdentity_180.2]; simp
  | succ n ih =>
    rw [pow_succ, primrecSuccIdentity_127 (pow_ne_zero _ hγ) hγ, ih]
    push_cast
    ring

theorem powLeOne_14 (K F : Type) [Field K] [Field F] [Algebra K F] (w : Valuation F Γ)
    (hw : PlaceImpl K w) (g h : F) (hg : 1 < w g) : ∃ n : ℕ, w (h / g ^ n) ≤ 1 := by
  have hg0 : g ≠ 0 := by
    rintro rfl
    simp at hg
  have hMem_25 : w g ≠ 0 := (w.ne_zero_iff).2 hg0
  have hPrimrecSuccEqBy_10 : primrecSucc (w g) < 0 := by
    have h1 := (primrecSuccIff_43 hMem_25 one_ne_zero (hw.1 g) primrecSuccIdentity_180.1).not.mp (not_le.2 hg)
    rw [primrecSuccIdentity_180.2] at h1
    omega
  by_cases hh : h = 0
  · exact ⟨0, by simp [hh]⟩
  refine ⟨(primrecSucc (w h)).natAbs, ?_⟩
  set n := (primrecSucc (w h)).natAbs with hn
  have hq : h / g ^ n ≠ 0 := div_ne_zero hh (pow_ne_zero _ hg0)
  have hsplit : primrecSucc (w h) = primrecSucc (w (h / g ^ n)) + n * primrecSucc (w g) := by
    conv_lhs => rw [show h = h / g ^ n * g ^ n by rw [div_mul_cancel₀ _ (pow_ne_zero _ hg0)]]
    rw [map_mul, map_pow, primrecSuccIdentity_127 ((w.ne_zero_iff).2 hq) (pow_ne_zero _ hMem_25),
      primrecSuccIdentity_218 hMem_25]
  rw [← map_one w, primrecSuccIff_43 ((w.ne_zero_iff).2 hq) (by simp) (hw.1 _) (hw.1 _),
    map_one, primrecSuccIdentity_180.2]
  have h1 : (n : ℤ) * primrecSucc (w g) ≤ -(n : ℤ) := by nlinarith
  have h2 : -(n : ℤ) ≤ primrecSucc (w h) := by
    rw [hn, Int.natCast_natAbs]
    exact neg_abs_le _
  linarith

theorem oneBound_433 (K F : Type) [Field K] [Field F] [Algebra K F] (w : Valuation F Γ)
    (hw : PlaceImpl K w) (ht : ∀ t, primrecSucc (w t) = 0) (g : F) : w g ≤ 1 := by
  by_cases hg : g = 0
  · simp [hg]
  rw [← map_one w, primrecSuccIff_43 ((w.ne_zero_iff).2 hg) (by simp) (hw.1 _) (hw.1 _), ht, ht]

theorem yMemV_6 (F L : Type) [Field F] [Field L] [Algebra F L] [FiniteDimensional F L]
    (V : ValuationSubring L) (hV : ∀ g, algebraMap F L g ∈ V) (y : L) : y ∈ V := by
  let _ : Algebra F V := ((algebraMap F L).codRestrict V hV).toAlgebra
  have : IsScalarTower F V L := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have hi : IsIntegral V y := (Algebra.IsIntegral.isIntegral (R := F) y).tower_top
  obtain ⟨z, hz⟩ := IsIntegrallyClosed.isIntegral_iff.1 hi
  rw [← hz]
  exact z.2

theorem minpolyLeOne_2 (K F L : Type) [Field K] [Field F] [Field L] [Algebra K F] [Algebra F L]
    [FiniteDimensional F L] (x : L) (w : Valuation F Γ) (hw : PlaceImpl K w)
    (hx : ∀ O : ValuationSubring L, (∀ g, algebraMap F L g ∈ O ↔ w g ≤ 1) → x ∈ O) (i : ℕ) :
    w ((minpoly F x).coeff i) ≤ 1 := by
  let A := w.valuationSubring
  let _ : Algebra A L := ((algebraMap F L).comp (algebraMap A F)).toAlgebra
  have : IsScalarTower A F L := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have hint : IsIntegral A x := by
    by_contra hn
    have hxR : x ∉ (integralClosure A L).toSubring := fun h =>
      hn ((mem_integralClosure_iff _ _).1 h)
    obtain ⟨V, hVarsSubsetV, hxV⟩ := Subring.exists_le_valuationSubring_of_isIntegrallyClosedIn hxR
    have hA : ∀ g, w g ≤ 1 → algebraMap F L g ∈ V := fun g hg =>
      hVarsSubsetV ((mem_integralClosure_iff A L).2 (isIntegral_algebraMap (x := (⟨g, hg⟩ : A))))
    by_cases hallImpl : ∀ g, algebraMap F L g ∈ V
    · exact hxV (yMemV_6 F L V hallImpl x)
    obtain ⟨g0Impl, hg0⟩ := not_forall.1 hallImpl
    refine hxV (hx V fun g => ⟨fun hgV => ?_, hA g⟩)
    by_contra hEvalEqZero
    obtain ⟨n, hn⟩ := powLeOne_14 K F w hw g g0Impl (not_le.1 hEvalEqZero)
    apply hg0
    have hg : g ≠ 0 := by
      rintro rfl
      simp at hEvalEqZero
    have : algebraMap F L g0Impl = algebraMap F L (g0Impl / g ^ n) * algebraMap F L g ^ n := by
      rw [← map_pow, ← map_mul, div_mul_cancel₀ _ (pow_ne_zero _ hg)]
    rw [this]
    exact mul_mem (hA _ hn) (pow_mem hgV n)
  have hminImpl := minpoly.isIntegrallyClosed_eq_field_fractions' F hint
  rw [hminImpl, Polynomial.coeff_map]
  exact ((minpoly A x).coeff i).2

theorem xEqAlgebraMap_5 (K F L : Type) [Field K] [IsAlgClosed K] [Field F] [Field L] [Algebra K F] [Algebra F L]
    [Algebra K L] [IsScalarTower K F L] [FiniteDimensional F L]
    (hconst : ∀ g : F, (∀ w : Valuation F Γ, PlaceImpl K w → w g ≤ 1) → ∃ c : K, g = algebraMap K F c) (x : L)
    (hx : ∀ w : Valuation F Γ, PlaceImpl K w → (∃ t, primrecSucc (w t) ≠ 0) → ∀ O : ValuationSubring L,
      (∀ g, algebraMap F L g ∈ O ↔ w g ≤ 1) → x ∈ O) :
    ∃ c : K, x = algebraMap K L c := by
  have hc : ∀ i, ∃ c : K, (minpoly F x).coeff i = algebraMap K F c := fun i =>
    hconst _ fun w hw => by
      by_cases ht : ∃ t, primrecSucc (w t) ≠ 0
      · exact minpolyLeOne_2 K F L x w hw (hx w hw ht) i
      · exact oneBound_433 K F w hw (fun t => not_not.1 (not_exists.1 ht t)) _
  have hlift : minpoly F x ∈ Polynomial.lifts (algebraMap K F) :=
    (Polynomial.lifts_iff_coeff_lifts _).2 fun n => by
      obtain ⟨c, hc⟩ := hc n
      exact ⟨c, hc.symm⟩
  have hxi : IsIntegral F x := Algebra.IsIntegral.isIntegral x
  obtain ⟨q, hq, -, hqm⟩ := Polynomial.lifts_and_natDegree_eq_and_monic hlift (minpoly.monic hxi)
  have hxK : IsIntegral K x := ⟨q, hqm, by
    rw [← Polynomial.aeval_def, ← Polynomial.aeval_map_algebraMap F, hq, minpoly.aeval]⟩
  obtain ⟨c, hc⟩ := minpoly.mem_range_of_degree_eq_one K x
    (IsAlgClosed.degree_eq_one_of_irreducible K (minpoly.irreducible hxK))
  exact ⟨c, hc.symm⟩

theorem algebraMapIff_46 (F L : Type) [Field F] [Field L] [Algebra F L] [Algebra.IsAlgebraic F L]
    (v : Valuation F Γ) : ∃ O : ValuationSubring L, ∀ g, algebraMap F L g ∈ O ↔ v g ≤ 1 := by
  classical
  let f : v.valuationSubring →+* L := (algebraMap F L).comp v.valuationSubring.subtype
  obtain ⟨A, hA, hloc⟩ := IsLocalRing.exists_factor_valuationRing f
  refine ⟨A, fun g => ⟨fun hg => ?_, fun hg => hA ⟨g, hg⟩⟩⟩
  by_contra hvImpl
  push Not at hvImpl
  have hg0 : g ≠ 0 := by
    rintro rfl
    simp at hvImpl
  have hinv : v g⁻¹ ≤ 1 := by
    rw [map_inv₀]
    exact (inv_lt_one₀ (lt_trans zero_lt_one hvImpl)).2 hvImpl |>.le
  have hu : IsUnit (f.codRestrict A.toSubring hA ⟨g⁻¹, hinv⟩) := by
    refine IsUnit.of_mul_eq_one ⟨algebraMap F L g, hg⟩ ?_
    apply Subtype.ext
    simp [f, hg0]
  obtain ⟨y, hy⟩ := (hloc.map_nonunit _ hu).exists_left_inv
  have hyg : (y : F) = g := by
    have h1 : (y : F) * g⁻¹ = 1 := by simpa using congrArg Subtype.val hy
    field_simp at h1
    exact h1
  have : v g ≤ 1 := hyg ▸ y.2
  exact absurd hvImpl (not_lt.2 this)

theorem oneIdentity_448 (γ : Γ) (h0 : γ ≠ 0) (hl : logLeNatAbs γ = 0) (ho : primrecSucc γ = 0) : γ = 1 := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp h0
  have h1 : (ofLex (Multiplicative.toAdd x)).1 = 0 := by simpa [logLeNatAbs] using hl
  have h2 : (ofLex (Multiplicative.toAdd x)).2 = 0 := by simpa [primrecSucc] using ho
  have h3 : x = 1 := by
    have h4 : ofLex (Multiplicative.toAdd x) = (0, 0) := Prod.ext h1 h2
    have h5 : Multiplicative.toAdd x = 0 := by
      rw [← toLex_ofLex (Multiplicative.toAdd x), h4]; rfl
    simpa using congrArg Multiplicative.ofAdd h5
  simp [h3]

theorem algebraMapEqOne_53 (K F : Type) [Field K] [Field F] [Algebra K F] (v : Valuation F Γ)
    (hvImpl : PlaceImpl K v) (c : K) (hc : c ≠ 0) : v (algebraMap K F c) = 1 :=
  oneIdentity_448 _ ((Valuation.ne_zero_iff v).mpr ((map_ne_zero (algebraMap K F)).mpr hc))
    (hvImpl.1 _) (hvImpl.2 c)

theorem xMemIdeal_9 (K F L : Type) [Field K] [Field F] [Field L] [Algebra K F] [Algebra F L]
    [Algebra K L] [IsScalarTower K F L] [CharZero K] (D : Derivation K F F)
    (idealInProof_7 : Derivation K L L) (hDL : ∀ g, idealInProof_7 (algebraMap F L g) = algebraMap F L (D g))
    (v : Valuation F Γ) (hvImpl : PlaceImpl K v) (hreg : ∀ g, v g ≤ 1 → v (D g) ≤ 1)
    (O : ValuationSubring L) (hO : ∀ g, algebraMap F L g ∈ O ↔ v g ≤ 1) (x : L) (g : F)
    (hg : v g = 1) (hx : x ^ 8 = algebraMap F L g) : x ∈ O ∧ idealInProof_7 x ∈ O := by
  have hg0 : g ≠ 0 := by
    intro h
    simp [h] at hg
  have hx0 : x ≠ 0 := by
    rintro rfl
    apply hg0
    apply (algebraMap F L).injective
    simpa using hx.symm
  have hValuationBound_2 : algebraMap F L g ∈ O := (hO g).2 hg.le
  have hxO : x ∈ O := by
    rcases O.mem_or_inv_mem x with h | h
    · exact h
    · have e : x = x ^ 8 * x⁻¹ ^ 7 := by field_simp
      rw [e, hx]
      exact mul_mem hValuationBound_2 (pow_mem h 7)
  refine ⟨hxO, ?_⟩
  have h8Impl : (8 : F) = algebraMap K F 8 := (map_ofNat (algebraMap K F) 8).symm
  have hPowEqOneLePow_6 : v (8 : F) = 1 := by
    rw [h8Impl]
    exact algebraMapEqOne_53 K F v hvImpl 8 (by norm_num)
  have hD : idealInProof_7 x = x * algebraMap F L (D g / (8 * g)) := by
    have e := idealInProof_7.leibniz_pow (a := x) 8
    rw [hx, hDL] at e
    rw [map_div₀, map_mul, ← hx, map_ofNat, e]
    simp only [nsmul_eq_mul, smul_eq_mul, Nat.add_one_sub_one]
    have hOfLex : (8 : L) ≠ 0 := by
      rw [← map_ofNat (algebraMap K L) 8]
      exact (map_ne_zero _).mpr (by norm_num)
    field_simp
    ring
  rw [hD]
  refine mul_mem hxO ((hO _).2 ?_)
  rw [map_div₀, map_mul, hPowEqOneLePow_6, hg, one_mul, div_one]
  exact hreg g hg.le

theorem zMemIdeal (K F L : Type) [Field K] [Field F] [Field L] [Algebra K F] [Algebra F L] [Algebra K L] [IsScalarTower K F L] [CharZero K] (D : Derivation K F F) (idealInProof_7 : Derivation K L L)
    (hDL : ∀ g, idealInProof_7 (algebraMap F L g) = algebraMap F L (D g)) (v : Valuation F Γ) (hvImpl : PlaceImpl K v)
    (hreg : ∀ g, v g ≤ 1 → v (D g) ≤ 1) (O : ValuationSubring L) (hO : ∀ g, algebraMap F L g ∈ O ↔ v g ≤ 1)
    (b : Fin 4 → L) (hb : ∀ i, ∃ g, v g = 1 ∧ b i ^ 8 = algebraMap F L g) (z : L)
    (hz : z ∈ Subring.closure ({x : L | ∃ g : F, v g ≤ 1 ∧ x = algebraMap F L g} ∪ Set.range b)) :
    z ∈ O ∧ idealInProof_7 z ∈ O := by
  refine Subring.closure_induction (p := fun z _ => z ∈ O ∧ idealInProof_7 z ∈ O) ?_ ?_ ?_ ?_ ?_ ?_ hz
  · rintro x (⟨g, hg, rfl⟩ | ⟨i, rfl⟩)
    · exact ⟨(hO g).2 hg, by rw [hDL]; exact (hO _).2 (hreg g hg)⟩
    · obtain ⟨g, hg, h8Impl⟩ := hb i
      exact xMemIdeal_9 K F L D idealInProof_7 hDL v hvImpl hreg O hO (b i) g hg h8Impl
  · simp only [map_zero]
    exact ⟨zero_mem O, zero_mem O⟩
  · exact ⟨one_mem O, by rw [Derivation.map_one_eq_zero]; exact zero_mem O⟩
  · rintro x y - - ⟨hx1, hx2⟩ ⟨hy1, hy2⟩
    exact ⟨add_mem hx1 hy1, by rw [map_add]; exact add_mem hx2 hy2⟩
  · rintro x - ⟨hx1, hx2⟩
    exact ⟨neg_mem hx1, by rw [map_neg]; exact neg_mem hx2⟩
  · rintro x y - - ⟨hx1, hx2⟩ ⟨hy1, hy2⟩
    refine ⟨mul_mem hx1 hy1, ?_⟩
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    exact add_mem (mul_mem hx1 hy2) (mul_mem hy1 hx2)

theorem multiplicativeIdentity_14 (γ : Γ) (h0 : γ ≠ 0) (hl : logLeNatAbs γ = 0) :
    γ = ((Multiplicative.ofAdd (toLex ((0 : ℝ), -primrecSucc γ)) : Multiplicative (ℝ ×ₗ ℤ)) : Γ) := by
  obtain ⟨x, rfl⟩ : ∃ x : Multiplicative (ℝ ×ₗ ℤ), γ = x := ⟨_, (WithZero.coe_unzero h0).symm⟩
  unfold logLeNatAbs at hl
  unfold primrecSucc
  rw [dif_neg h0] at hl ⊢
  rw [neg_neg, ← hl]
  rfl

theorem multiplicativeIff_4 (a b : ℤ) :
    ((Multiplicative.ofAdd (toLex ((0 : ℝ), a)) : Multiplicative (ℝ ×ₗ ℤ)) : Γ) ≤
      ((Multiplicative.ofAdd (toLex ((0 : ℝ), b)) : Multiplicative (ℝ ×ₗ ℤ)) : Γ) ↔ a ≤ b := by
  rw [WithZero.coe_le_coe, Multiplicative.ofAdd_le, Prod.Lex.toLex_le_toLex]
  simp

theorem multiplicativeIdentity_36 :
    (1 : Γ) = ((Multiplicative.ofAdd (toLex ((0 : ℝ), (0 : ℤ))) : Multiplicative (ℝ ×ₗ ℤ)) : Γ) :=
  rfl

theorem algebraMapEqOne_49 (K F : Type) [Field K] [Field F] [Algebra K F] (v : Valuation F Γ)
    (hvImpl : PlaceImpl K v) (c : K) (hc : c ≠ 0) : v (algebraMap K F c) = 1 := by
  have h0 : v (algebraMap K F c) ≠ 0 := (Valuation.ne_zero_iff v).2 ((map_ne_zero _).2 hc)
  rw [multiplicativeIdentity_14 _ h0 (hvImpl.1 _), hvImpl.2 c, neg_zero, multiplicativeIdentity_36]

theorem algebraMapLeOne_44 (K F : Type) [Field K] [Field F] [Algebra K F] (v : Valuation F Γ)
    (hvImpl : PlaceImpl K v) (c : K) : v (algebraMap K F c) ≤ 1 := by
  by_cases hc : c = 0
  · simp [hc]
  · exact (algebraMapEqOne_49 K F v hvImpl c hc).le

theorem oneBound_329 (K F : Type) [Field K] [Field F] [Algebra K F] (v : Valuation F Γ)
    (hvImpl : PlaceImpl K v) (π : F) (hπ : primrecSucc (v π) = 1) (x : F) (hx : v x < 1) : v (x / π) ≤ 1 := by
  have hValueNeZero : v π ≠ 0 := by
    intro h
    rw [h] at hπ
    simp [primrecSucc] at hπ
  rw [map_div₀, div_le_one₀ (zero_lt_iff.2 hValueNeZero)]
  by_cases hx0 : v x = 0
  · rw [hx0]
    exact zero_le
  rw [multiplicativeIdentity_14 _ hx0 (hvImpl.1 x)] at hx ⊢
  rw [multiplicativeIdentity_14 _ hValueNeZero (hvImpl.1 π), hπ, multiplicativeIff_4]
  rw [multiplicativeIdentity_36, WithZero.coe_lt_coe, Multiplicative.ofAdd_lt, Prod.Lex.toLex_lt_toLex] at hx
  simp at hx
  omega

theorem valuationLeOne_99 (F L : Type) [Field F] [Field L] [Algebra F L] (v : Valuation F Γ)
    (O : ValuationSubring L) (hO : ∀ g, algebraMap F L g ∈ O ↔ v g ≤ 1) (g : F) (hg : v g ≤ 1) :
    O.valuation (algebraMap F L g) ≤ 1 :=
  (O.valuation_le_one_iff _).2 ((hO g).2 hg)

theorem valuationLtOne_208 (F L : Type) [Field F] [Field L] [Algebra F L] (v : Valuation F Γ)
    (O : ValuationSubring L) (hO : ∀ g, algebraMap F L g ∈ O ↔ v g ≤ 1) (g : F) (hg : v g < 1) :
    O.valuation (algebraMap F L g) < 1 := by
  by_cases hg0 : g = 0
  · simp [hg0]
  by_contra h
  rw [not_lt] at h
  have hL0Impl : 0 < O.valuation (algebraMap F L g) := lt_of_lt_of_le zero_lt_one h
  have hinv : algebraMap F L g⁻¹ ∈ O := by
    rw [← O.valuation_le_one_iff, map_inv₀, map_inv₀]
    exact (inv_le_one₀ hL0Impl).2 h
  have h2 := (hO _).1 hinv
  rw [map_inv₀, inv_le_one₀ ((Valuation.pos_iff v).2 hg0)] at h2
  exact absurd hg (not_lt.2 h2)

theorem valuationEqOne_184 (F L : Type) [Field F] [Field L] [Algebra F L] (v : Valuation F Γ)
    (O : ValuationSubring L) (hO : ∀ g, algebraMap F L g ∈ O ↔ v g ≤ 1) (g : F) (hg : v g = 1) :
    O.valuation (algebraMap F L g) = 1 := by
  have hg0 : g ≠ 0 := by
    rintro rfl
    simp at hg
  have h1 := valuationLeOne_99 F L v O hO g hg.le
  have h2 := valuationLeOne_99 F L v O hO g⁻¹ (by rw [map_inv₀, hg, inv_one])
  rw [map_inv₀, map_inv₀] at h2
  have hL0Impl : 0 < O.valuation (algebraMap F L g) :=
    (Valuation.pos_iff _).2 ((map_ne_zero _).2 hg0)
  exact le_antisymm h1 ((inv_le_one₀ hL0Impl).1 h2)

theorem valuationEqAlgebraMap_8 (K F L : Type) [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Field L]
    [Algebra K F] [Algebra F L] [Algebra K L] [IsScalarTower K F L] (v : Valuation F Γ)
    (hvImpl : PlaceImpl K v) (π : F) (hπ : primrecSucc (v π) = 1)
    (hres : ∀ g, v g ≤ 1 → ∃ c : K, v (g - algebraMap K F c) < 1) (O : ValuationSubring L)
    (hO : ∀ g, algebraMap F L g ∈ O ↔ v g ≤ 1) (S : Subring L)
    (hS : ∀ g, v g ≤ 1 → algebraMap F L g ∈ S) (b : L) (hbSImpl : b ∈ S) (g : F) (hg : v g = 1)
    (hb : b ^ 8 = algebraMap F L g) :
    ∃ (c : K) (z' s' : L), z' ∈ S ∧ s' ∈ S ∧ O.valuation s' = 1 ∧
      (b - algebraMap K L c) * s' = algebraMap F L π * z' := by
  obtain ⟨c, hc⟩ := hres g hg.le
  have hc0 : c ≠ 0 := by
    rintro rfl
    rw [map_zero, sub_zero, hg] at hc
    exact lt_irrefl _ hc
  set p : Polynomial K := Polynomial.X ^ 8 - Polynomial.C c with hSpanIdentity
  have hmonImpl : p.Monic := Polynomial.monic_X_pow_sub_C c (by norm_num)
  have hp := (IsAlgClosed.splits p).eq_prod_roots_of_monic hmonImpl
  have hnd : p.roots.Nodup :=
    Polynomial.nodup_roots (Polynomial.separable_X_pow_sub_C c (by norm_num) hc0)
  have logHeightLeFinrank : b ^ 8 - algebraMap K L c = (p.roots.map (fun r => b - algebraMap K L r)).prod := by
    have h := congrArg (Polynomial.aeval b) hp
    rw [map_multiset_prod, Multiset.map_map] at h
    simpa [hSpanIdentity, Function.comp_def] using h
  have hgcImpl : algebraMap F L (g - algebraMap K F c) = b ^ 8 - algebraMap K L c := by
    rw [map_sub, hb, ← IsScalarTower.algebraMap_apply]
  have finsuppSingle_53 := valuationLtOne_208 F L v O hO _ hc
  have hconst : ∀ r : K, algebraMap K L r ∈ S := fun r => by
    rw [IsScalarTower.algebraMap_apply K F L]
    exact hS _ (algebraMapLeOne_44 K F v hvImpl r)
  obtain ⟨tendstoGtAtTop, hr0, hRootsValuation⟩ : ∃ tendstoGtAtTop ∈ p.roots, O.valuation (b - algebraMap K L tendstoGtAtTop) < 1 := by
    by_contra hallImpl
    simp only [not_exists, not_and, not_lt] at hallImpl
    have h1 : 1 ≤ ((p.roots.map (fun r => b - algebraMap K L r)).map O.valuation).prod := by
      apply Multiset.one_le_prod
      intro a ha
      obtain ⟨x, hx, rfl⟩ := Multiset.mem_map.1 ha
      obtain ⟨r, hr, rfl⟩ := Multiset.mem_map.1 hx
      exact hallImpl r hr
    rw [← map_multiset_prod, ← logHeightLeFinrank, ← hgcImpl] at h1
    exact absurd finsuppSingle_53 (not_lt.2 h1)
  refine ⟨tendstoGtAtTop, algebraMap F L ((g - algebraMap K F c) / π),
    ((p.roots.erase tendstoGtAtTop).map (fun r => b - algebraMap K L r)).prod, ?_, ?_, ?_, ?_⟩
  · exact hS _ (oneBound_329 K F v hvImpl π hπ _ hc)
  · apply Subring.multiset_prod_mem
    intro a ha
    obtain ⟨r, -, rfl⟩ := Multiset.mem_map.1 ha
    exact sub_mem hbSImpl (hconst r)
  · rw [map_multiset_prod]
    apply Multiset.prod_eq_one
    intro a ha
    obtain ⟨x, hx, rfl⟩ := Multiset.mem_map.1 ha
    obtain ⟨r, hr, rfl⟩ := Multiset.mem_map.1 hx
    have hNeInProof : r ≠ tendstoGtAtTop := ((Multiset.Nodup.mem_erase_iff hnd).1 hr).1
    have h1 : O.valuation (algebraMap K L (tendstoGtAtTop - r)) = 1 := by
      rw [IsScalarTower.algebraMap_apply K F L]
      exact valuationEqOne_184 F L v O hO _ (algebraMapEqOne_49 K F v hvImpl _ (sub_ne_zero.2 hNeInProof.symm))
    have heq : b - algebraMap K L r = (b - algebraMap K L tendstoGtAtTop) + algebraMap K L (tendstoGtAtTop - r) := by
      rw [map_sub]
      ring
    rw [heq, Valuation.map_add_eq_of_lt_right _ (h1 ▸ hRootsValuation), h1]
  · have hValueNeZero : π ≠ 0 := by
      rintro rfl
      simp [primrecSucc] at hπ
    rw [Multiset.prod_map_erase (f := fun r => b - algebraMap K L r) hr0, ← logHeightLeFinrank, ← hgcImpl, ← map_mul,
      mul_div_cancel₀ _ hValueNeZero]

theorem valuationEqAlgebraMap_5 (K F L : Type) [Field K] [Field F] [Field L] [Algebra K F] [Algebra F L]
    [Algebra K L] (O : ValuationSubring L) (π : F) (S : Subring L)
    (hconst : ∀ r : K, algebraMap K L r ∈ S) (z1Impl z2Impl : L)
    (h1 : ∃ (c : K) (z' s' : L), z' ∈ S ∧ s' ∈ S ∧ O.valuation s' = 1 ∧
      (z1Impl - algebraMap K L c) * s' = algebraMap F L π * z')
    (h2 : ∃ (c : K) (z' s' : L), z' ∈ S ∧ s' ∈ S ∧ O.valuation s' = 1 ∧
      (z2Impl - algebraMap K L c) * s' = algebraMap F L π * z') (hz2 : z2Impl ∈ S) :
    (∃ (c : K) (z' s' : L), z' ∈ S ∧ s' ∈ S ∧ O.valuation s' = 1 ∧
      (z1Impl + z2Impl - algebraMap K L c) * s' = algebraMap F L π * z') ∧
    (∃ (c : K) (z' s' : L), z' ∈ S ∧ s' ∈ S ∧ O.valuation s' = 1 ∧
      (z1Impl * z2Impl - algebraMap K L c) * s' = algebraMap F L π * z') := by
  obtain ⟨c1, y1Impl, s1, hy1, hs1, hv1, e1⟩ := h1
  obtain ⟨c2, y2, s2, hy2, hs2Impl, hv2Impl, e2⟩ := h2
  have hc1 : algebraMap K L c1 ∈ S := hconst c1
  refine ⟨⟨c1 + c2, y1Impl * s2 + y2 * s1, s1 * s2, add_mem (mul_mem hy1 hs2Impl) (mul_mem hy2 hs1),
    mul_mem hs1 hs2Impl, by rw [map_mul, hv1, hv2Impl, one_mul], ?_⟩,
    ⟨c1 * c2, y1Impl * z2Impl * s2 + algebraMap K L c1 * y2 * s1, s1 * s2, ?_, mul_mem hs1 hs2Impl,
      by rw [map_mul, hv1, hv2Impl, one_mul], ?_⟩⟩
  · rw [map_add]
    linear_combination s2 * e1 + s1 * e2
  · exact add_mem (mul_mem (mul_mem hy1 hz2) hs2Impl) (mul_mem (mul_mem hc1 hy2) hs1)
  · rw [map_mul]
    linear_combination z2Impl * s2 * e1 + algebraMap K L c1 * s1 * e2

theorem subringEqAlgebraMap_2 (K F L : Type) [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Field L] [Algebra K F] [Algebra F L]
    [Algebra K L] [IsScalarTower K F L] (v : Valuation F Γ) (hvImpl : PlaceImpl K v) (π : F) (hπ : primrecSucc (v π) = 1)
    (hres : ∀ g, v g ≤ 1 → ∃ c : K, v (g - algebraMap K F c) < 1) (O : ValuationSubring L)
    (hO : ∀ g, algebraMap F L g ∈ O ↔ v g ≤ 1) (b : Fin 4 → L) (hb : ∀ i, ∃ g, v g = 1 ∧ b i ^ 8 = algebraMap F L g)
    (z : L) (hz : z ∈ Subring.closure ({x : L | ∃ g : F, v g ≤ 1 ∧ x = algebraMap F L g} ∪ Set.range b)) :
    ∃ (c : K) (z' s' : L), z' ∈ Subring.closure ({x : L | ∃ g : F, v g ≤ 1 ∧ x = algebraMap F L g} ∪ Set.range b) ∧ s' ∈ Subring.closure ({x : L | ∃ g : F, v g ≤ 1 ∧ x = algebraMap F L g} ∪ Set.range b) ∧
      O.valuation s' = 1 ∧ (z - algebraMap K L c) * s' = algebraMap F L π * z' := by
  have hS : ∀ g, v g ≤ 1 → algebraMap F L g ∈
      Subring.closure ({x : L | ∃ g : F, v g ≤ 1 ∧ x = algebraMap F L g} ∪ Set.range b) :=
    fun g hg => Subring.subset_closure (Or.inl ⟨g, hg, rfl⟩)
  have hconst : ∀ r : K, algebraMap K L r ∈
      Subring.closure ({x : L | ∃ g : F, v g ≤ 1 ∧ x = algebraMap F L g} ∪ Set.range b) := by
    intro r
    rw [IsScalarTower.algebraMap_apply K F L]
    exact hS _ (algebraMapLeOne_44 K F v hvImpl r)
  have hValueNeZero : π ≠ 0 := by
    rintro rfl
    simp [primrecSucc] at hπ
  induction hz using Subring.closure_induction with
  | mem x hx =>
    rcases hx with ⟨g, hg, rfl⟩ | ⟨i, rfl⟩
    · obtain ⟨c, hc⟩ := hres g hg
      refine ⟨c, algebraMap F L ((g - algebraMap K F c) / π), 1,
        hS _ (oneBound_329 K F v hvImpl π hπ _ hc), one_mem _, map_one _, ?_⟩
      rw [mul_one, ← map_mul, mul_div_cancel₀ _ hValueNeZero, map_sub, ← IsScalarTower.algebraMap_apply]
    · obtain ⟨g, hg, hPowIdentity_15⟩ := hb i
      exact valuationEqAlgebraMap_8 K F L v hvImpl π hπ hres O hO _ hS (b i)
        (Subring.subset_closure (Or.inr ⟨i, rfl⟩)) g hg hPowIdentity_15
  | zero => exact ⟨0, 0, 1, zero_mem _, one_mem _, map_one _, by simp⟩
  | one => exact ⟨1, 0, 1, zero_mem _, one_mem _, map_one _, by simp⟩
  | add x y hx hy h1 h2 => exact (valuationEqAlgebraMap_5 K F L O π _ hconst x y h1 h2 hy).1
  | neg x hx h1 =>
    obtain ⟨c, z', s', hz', hs', hv', e⟩ := h1
    refine ⟨-c, -z', s', neg_mem hz', hs', hv', ?_⟩
    rw [map_neg]
    linear_combination -e
  | mul x y hx hy h1 h2 => exact (valuationEqAlgebraMap_5 K F L O π _ hconst x y h1 h2 hy).2

theorem primrecSuccIdentity_48 (γ δ : Γ) (hγ : γ ≠ 0) (hδ : δ ≠ 0) (hlg : logLeNatAbs γ = 0) (hLogLePow_21 : logLeNatAbs δ = 0)
    (subgroupZMod_3 : primrecSucc δ = 1) : γ = δ ^ primrecSucc γ := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp hγ
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.mp hδ
  simp only [logLeNatAbs, primrecSucc, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe] at hlg hLogLePow_21 subgroupZMod_3 ⊢
  rw [← WithZero.coe_zpow, WithZero.coe_inj]
  apply Multiplicative.toAdd.injective
  apply ofLex.injective
  rw [toAdd_zpow]
  have hy : (ofLex (Multiplicative.toAdd y)).2 = -1 := by omega
  ext
  · simp [hlg, hLogLePow_21]
  · simp [hy]

theorem oneStrictBound_39 (δ : Γ) (hδ : δ ≠ 0) (hl : logLeNatAbs δ = 0) (subgroupZMod_3 : primrecSucc δ = 1) : δ < 1 := by
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.mp hδ
  simp only [logLeNatAbs, primrecSucc, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe] at hl subgroupZMod_3
  rw [← WithZero.coe_one, WithZero.coe_lt_coe, ← Multiplicative.toAdd_lt, toAdd_one]
  have hy : Multiplicative.toAdd y = toLex ((0 : ℝ), (-1 : ℤ)) := by
    apply ofLex.injective
    ext
    · simpa using hl
    · simp only [ofLex_toLex]; omega
  rw [hy, Prod.Lex.lt_iff]
  right
  simp

theorem algebraMapEqMul_16 (K F L : Type) [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Field L] [Algebra K F] [Algebra F L]
    [Algebra K L] [IsScalarTower K F L] (v : Valuation F Γ) (hvImpl : PlaceImpl K v) (π : F) (hπ : primrecSucc (v π) = 1)
    (hres : ∀ g, v g ≤ 1 → ∃ c : K, v (g - algebraMap K F c) < 1) (w : Fin 4 → F) (hw : ∀ i, w i ≠ 0)
    (h8Impl : ∀ i, (8 : ℤ) ∣ primrecSucc (v (w i))) (a : Fin 4 → L) (ha : ∀ i, a i ^ 8 = algebraMap F L (w i))
    (hgen : Algebra.adjoin F (Set.range a) = ⊤) (O : ValuationSubring L)
    (hO : ∀ g, algebraMap F L g ∈ O ↔ v g ≤ 1) :
    ∃ b : Fin 4 → L, (∀ i, ∃ g, v g = 1 ∧ b i ^ 8 = algebraMap F L g) ∧ ∀ y ∈ O, ∃ z s : L,
      z ∈ Subring.closure ({x : L | ∃ g : F, v g ≤ 1 ∧ x = algebraMap F L g} ∪ Set.range b) ∧ s ∈ Subring.closure ({x : L | ∃ g : F, v g ≤ 1 ∧ x = algebraMap F L g} ∪ Set.range b) ∧ O.valuation s = 1 ∧ y * s = z := by
  have hlg := hvImpl.1
  have hValuationDistinct_11 : v π ≠ 0 := by
    intro h
    rw [h] at hπ
    simp [primrecSucc] at hπ
  have hValueNeZero : π ≠ 0 := fun h => hValuationDistinct_11 (by rw [h, map_zero])
  have hOfLex_2 : v π < 1 := oneStrictBound_39 (v π) hValuationDistinct_11 (hlg π) hπ
  have hvalImpl : ∀ g : F, g ≠ 0 → v g = v π ^ primrecSucc (v g) := fun g hg =>
    primrecSuccIdentity_48 _ _ ((map_ne_zero v).2 hg) hValuationDistinct_11 (hlg g) (hlg π) hπ
  have hp0 : algebraMap F L π ≠ 0 := (map_ne_zero _).2 hValueNeZero
  have hKBound_2 : ∀ i, primrecSucc (v (w i)) = 8 * (primrecSucc (v (w i)) / 8) := fun i =>
    (Int.mul_ediv_cancel' (h8Impl i)).symm
  let b : Fin 4 → L := fun i => a i / algebraMap F L π ^ (primrecSucc (v (w i)) / 8)
  have hb : ∀ i, ∃ g, v g = 1 ∧ b i ^ 8 = algebraMap F L g := by
    intro i
    refine ⟨w i / π ^ (8 * (primrecSucc (v (w i)) / 8)), ?_, ?_⟩
    · rw [map_div₀, map_zpow₀, ← hKBound_2 i, ← hvalImpl (w i) (hw i)]
      exact div_self ((map_ne_zero v).2 (hw i))
    · simp only [b, div_pow, ha i, map_div₀, map_zpow₀]
      rw [← zpow_natCast (_ ^ _), ← zpow_mul, mul_comm]
      norm_num
  set S : Subring L := Subring.closure
    ({x : L | ∃ g : F, v g ≤ 1 ∧ x = algebraMap F L g} ∪ Set.range b) with hS
  have hSO : ∀ x ∈ S, x ∈ O := by
    intro x hx
    have hle : S ≤ O.toSubring := by
      rw [hS, Subring.closure_le]
      rintro x (⟨g, hg, rfl⟩ | ⟨i, rfl⟩)
      · exact (hO g).2 hg
      · obtain ⟨g, hg1, hSubDepLtOne⟩ := hb i
        by_cases hb0Impl : b i = 0
        · rw [hb0Impl]
          exact O.zero_mem
        have h1 : b i ^ 8 ∈ O := hSubDepLtOne ▸ (hO g).2 hg1.le
        rcases O.mem_or_inv_mem (b i) with h | h
        · exact h
        · have e : b i = b i ^ 8 * (b i)⁻¹ ^ 7 := by
            rw [inv_pow, ← div_eq_mul_inv, eq_div_iff (pow_ne_zero _ hb0Impl)]
            ring
          show b i ∈ O
          rw [e]
          exact mul_mem h1 (pow_mem h 7)
    exact hle hx
  have hIsBlowupAlongIdealSheafIdentity : algebraMap F L π ∈ S := Subring.subset_closure (Or.inl ⟨π, hOfLex_2.le, rfl⟩)
  have valuationInProof_92 : O.valuation (algebraMap F L π) < 1 := by
    refine lt_of_le_of_ne ((O.valuation_le_one_iff _).2 ((hO π).2 hOfLex_2.le)) fun h => ?_
    have hi : (algebraMap F L π)⁻¹ ∈ O :=
      (O.valuation_le_one_iff _).1 (by rw [map_inv₀, h, inv_one])
    rw [← map_inv₀, hO, map_inv₀] at hi
    have : (1 : Γ) ≤ v π := by
      calc (1 : Γ) = v π * (v π)⁻¹ := (mul_inv_cancel₀ hValuationDistinct_11).symm
        _ ≤ v π := mul_le_of_le_one_right' hi
    exact absurd hOfLex_2 (not_lt.2 this)
  have hOneBound_27 : ∀ c : K, c ≠ 0 → O.valuation (algebraMap K L c) = 1 := by
    intro c hc
    have hc' : algebraMap K F c ≠ 0 := (map_ne_zero _).2 hc
    have h1 : v (algebraMap K F c) = 1 := by rw [hvalImpl _ hc', hvImpl.2 c, zpow_zero]
    rw [IsScalarTower.algebraMap_apply K F L]
    apply le_antisymm ((O.valuation_le_one_iff _).2 ((hO _).2 h1.le))
    have hi : (algebraMap F L (algebraMap K F c))⁻¹ ∈ O := by
      rw [← map_inv₀]
      exact (hO _).2 (by rw [map_inv₀, h1, inv_one])
    rw [← O.valuation_le_one_iff, map_inv₀] at hi
    have hNeInProof : O.valuation (algebraMap F L (algebraMap K F c)) ≠ 0 :=
      (map_ne_zero _).2 ((map_ne_zero _).2 hc')
    calc (1 : O.ValueGroup) = O.valuation (algebraMap F L (algebraMap K F c)) *
          (O.valuation (algebraMap F L (algebraMap K F c)))⁻¹ := (mul_inv_cancel₀ hNeInProof).symm
      _ ≤ O.valuation (algebraMap F L (algebraMap K F c)) := mul_le_of_le_one_right' hi
  have hgen' : Algebra.adjoin F (Set.range b) = ⊤ := by
    rw [eq_top_iff, ← hgen, Algebra.adjoin_le_iff]
    rintro _ ⟨i, rfl⟩
    have e : a i = algebraMap F L (π ^ (primrecSucc (v (w i)) / 8)) * b i := by
      simp only [b, map_zpow₀]
      rw [mul_div_cancel₀ _ (zpow_ne_zero _ hp0)]
    rw [e]
    exact Subalgebra.mul_mem _ (Subalgebra.algebraMap_mem _ _) (Algebra.subset_adjoin ⟨i, rfl⟩)
  have hrep : ∀ y : L, ∃ n : ℕ, ∃ z0 ∈ S, y * algebraMap F L π ^ n = z0 := by
    intro y
    have hy : y ∈ Algebra.adjoin F (Set.range b) := hgen' ▸ Algebra.mem_top
    induction hy using Algebra.adjoin_induction with
    | mem x hx => exact ⟨0, x, Subring.subset_closure (Or.inr hx), by simp⟩
    | algebraMap g =>
      by_cases hg : g = 0
      · exact ⟨0, 0, S.zero_mem, by simp [hg]⟩
      refine ⟨(-primrecSucc (v g)).toNat, algebraMap F L (g * π ^ (-primrecSucc (v g)).toNat),
        Subring.subset_closure (Or.inl ⟨_, ?_, rfl⟩), by simp⟩
      have hValuationIdentity_4 := hvalImpl g hg
      generalize primrecSucc (v g) = m at hValuationIdentity_4 ⊢
      rw [map_mul, map_pow, hValuationIdentity_4, ← zpow_natCast, ← zpow_add₀ hValuationDistinct_11]
      have hm : m + ((-m).toNat : ℤ) = ((m + ((-m).toNat : ℤ)).toNat : ℤ) :=
        (Int.toNat_of_nonneg (by omega)).symm
      rw [hm, zpow_natCast]
      exact pow_le_one' hOfLex_2.le _
    | add x y _ _ hx hy =>
      obtain ⟨n1, z1Impl, hz1Impl, e1⟩ := hx
      obtain ⟨n2Impl, z2Impl, hz2, e2⟩ := hy
      refine ⟨n1 + n2Impl, z1Impl * algebraMap F L π ^ n2Impl + z2Impl * algebraMap F L π ^ n1,
        S.add_mem (S.mul_mem hz1Impl (S.pow_mem hIsBlowupAlongIdealSheafIdentity _)) (S.mul_mem hz2 (S.pow_mem hIsBlowupAlongIdealSheafIdentity _)), ?_⟩
      rw [← e1, ← e2]
      ring
    | mul x y _ _ hx hy =>
      obtain ⟨n1, z1Impl, hz1Impl, e1⟩ := hx
      obtain ⟨n2Impl, z2Impl, hz2, e2⟩ := hy
      refine ⟨n1 + n2Impl, z1Impl * z2Impl, S.mul_mem hz1Impl hz2, ?_⟩
      rw [← e1, ← e2]
      ring
  have hdesc : ∀ n : ℕ, ∀ y ∈ O, ∀ z0 ∈ S, y * algebraMap F L π ^ n = z0 →
      ∃ z ∈ S, ∃ s ∈ S, O.valuation s = 1 ∧ y * s = z := by
    intro n
    induction n with
    | zero =>
      intro y _ z0 hz0Impl e
      exact ⟨z0, hz0Impl, 1, S.one_mem, map_one _, by rw [← e]; simp⟩
    | succ n ih =>
      intro y hy z0 hz0Impl e
      obtain ⟨c, z', s', hz', hs', hs1, hc⟩ := subringEqAlgebraMap_2 K F L v hvImpl π hπ hres O hO b hb z0 hz0Impl
      have hc0 : c = 0 := by
        by_contra hc0
        have h1 := hOneBound_27 c hc0
        have e2 : algebraMap K L c * s' = z0 * s' - algebraMap F L π * z' := by
          rw [← hc]
          ring
        have hy1 : O.valuation y ≤ 1 := (O.valuation_le_one_iff _).2 hy
        have hz1Impl : O.valuation z' ≤ 1 := (O.valuation_le_one_iff _).2 (hSO z' hz')
        have hA : O.valuation (z0 * s') < 1 := by
          rw [← e, map_mul, hs1, mul_one, map_mul, map_pow, pow_succ, ← mul_assoc]
          refine lt_of_le_of_lt (mul_le_mul_left (mul_le_one' hy1 (pow_le_one' valuationInProof_92.le _)) _) ?_
          rwa [one_mul]
        have hB : O.valuation (algebraMap F L π * z') < 1 := by
          rw [map_mul]
          exact lt_of_le_of_lt (mul_le_of_le_one_right' hz1Impl) valuationInProof_92
        have hC := O.valuation.map_sub (z0 * s') (algebraMap F L π * z')
        rw [← e2, map_mul, h1, hs1, one_mul] at hC
        exact absurd (lt_of_le_of_lt hC (max_lt hA hB)) (lt_irrefl _)
      rw [hc0, map_zero, sub_zero] at hc
      have e3Impl : (y * s') * algebraMap F L π ^ n = z' := by
        apply mul_left_cancel₀ hp0
        rw [← hc, ← e]
        ring
      obtain ⟨z, hz, s, hs, hs1', e4⟩ := ih (y * s') (mul_mem hy (hSO s' hs')) z' hz' e3Impl
      exact ⟨z, hz, s' * s, S.mul_mem hs' hs, by rw [map_mul, hs1, hs1', one_mul],
        by rw [← e4]; ring⟩
  refine ⟨b, hb, fun y hy => ?_⟩
  obtain ⟨n, z0, hz0Impl, e⟩ := hrep y
  obtain ⟨z, hz, s, hs, hs1, e'⟩ := hdesc n y hy z0 hz0Impl e
  exact ⟨z, s, hz, hs, hs1, e'⟩

theorem primrecSuccEqZero_82 : primrecSucc (1 : Γ) = 0 := by
  unfold primrecSucc
  simp
  rfl

theorem primrecSuccIff_65 (γ : Γ) (h : logLeNatAbs γ = 0) : γ ≤ 1 ↔ 0 ≤ primrecSucc γ := by
  rcases eq_or_ne γ 0 with rfl | hγ
  · simp [primrecSucc]
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp hγ
  simp only [logLeNatAbs, primrecSucc, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe] at h ⊢
  rw [← WithZero.coe_one, WithZero.coe_le_coe, ← Multiplicative.toAdd_le, toAdd_one,
    Prod.Lex.le_iff]
  simp only [ofLex_zero, Prod.fst_zero, Prod.snd_zero, h, lt_irrefl, true_and, false_or]
  omega


theorem idealMemPoints (K F L : Type) [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Field L] [Algebra K F] [Algebra F L]
    [Algebra K L] [IsScalarTower K F L] (D : Derivation K F F) (idealInProof_7 : Derivation K L L)
    (hDL : ∀ g, idealInProof_7 (algebraMap F L g) = algebraMap F L (D g)) (u : Fin 4 → F) (a : Fin 4 → L)
    (hF : IsCurveFunctionField K F) (hD : PairSpaceCondition D) (hu : ∀ i, u i ≠ 0) (hu0 : u 0 = 1)
    (isIntegralInProof_181 : PlacePrimrecSuccCondition K u (fun _ e => 8 ∣ e)) (ha : ∀ i, a i ^ 8 = algebraMap F L (u i))
    (hgen : Algebra.adjoin F (Set.range a) = ⊤) (v : Valuation F Γ) (hvImpl : PlaceImpl K v) (ht : ∃ t, primrecSucc (v t) ≠ 0)
    (O : ValuationSubring L) (hO : ∀ g, algebraMap F L g ∈ O ↔ v g ≤ 1) :
    (∀ y ∈ O, idealInProof_7 y ∈ O) ∧ O ∈ pointsImpl K L := by
  obtain ⟨v', hv', ⟨π, hπ⟩, hvv⟩ := placeIff_6 K F v hvImpl ht
  have hres := algebraMapLtOne_37 K F hF v' hv' ⟨π, by rw [hπ]; exact one_ne_zero⟩
  have hreg : ∀ g, v' g ≤ 1 → v' (D g) ≤ 1 := hD.reg v' hv'
  have hO' : ∀ g, algebraMap F L g ∈ O ↔ v' g ≤ 1 := fun g => (hO g).trans (hvv g).symm
  have hA := isIntegralInProof_181 v' hv' ⟨π, hπ⟩
  have h8Impl : ∀ i, (8 : ℤ) ∣ primrecSucc (v' (u i)) := by
    intro i
    have hi : (8 : ℤ) ∣ primrecSucc (v' (u i)) - primrecSucc (maxCoordinateValuation v' u) := hA i
    have h0 : (8 : ℤ) ∣ primrecSucc (v' (u 0)) - primrecSucc (maxCoordinateValuation v' u) := hA 0
    rw [hu0, map_one, primrecSuccEqZero_82, zero_sub, dvd_neg] at h0
    simpa using dvd_add hi h0
  obtain ⟨b, hb, hy⟩ := algebraMapEqMul_16 K F L v' hv' π hπ hres u hu h8Impl a ha hgen O hO'
  have hH := fun z hz => zMemIdeal K F L D idealInProof_7 hDL v' hv' hreg O hO' b hb z hz
  have hSDistinct_2 : ∀ s : L, O.valuation s = 1 → s ≠ 0 ∧ s⁻¹ ∈ O := by
    intro s hs
    have hs0 : s ≠ 0 := by rintro rfl; simp at hs
    refine ⟨hs0, ?_⟩
    rw [← O.valuation_le_one_iff, map_inv₀, hs, inv_one]
  have hconst : ∀ c : K, algebraMap K L c ∈ O := by
    intro c
    rw [IsScalarTower.algebraMap_apply K F L, hO', primrecSuccIff_65 _ (hv'.1 _), hv'.2 c]
  have hWithZeroIdentity_3 : O.valuation (algebraMap F L π) < 1 := by
    have hle : v' π ≤ 1 := (primrecSuccIff_65 _ (hv'.1 π)).2 (by rw [hπ]; norm_num)
    have primrecSuccPolynomial : v' π ≠ 1 := by
      intro h; rw [h, primrecSuccEqZero_82] at hπ; exact zero_ne_one hπ
    have hValueNeZero : π ≠ 0 := by rintro rfl; rw [map_zero] at hπ; simp [primrecSucc] at hπ
    refine lt_of_le_of_ne ((O.valuation_le_one_iff _).2 ((hO' π).2 hle)) fun h => primrecSuccPolynomial ?_
    have hinv : v' π⁻¹ ≤ 1 := by
      rw [← hO', map_inv₀, ← O.valuation_le_one_iff, map_inv₀, h, inv_one]
    have h1 : v' π * v' π⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel₀ hValueNeZero, map_one]
    refine le_antisymm hle ?_
    calc (1 : Γ) = v' π * v' π⁻¹ := h1.symm
      _ ≤ v' π * 1 := mul_le_mul_right hinv _
      _ = v' π := mul_one _
  have hres' : ∀ z ∈ Subring.closure
      ({x : L | ∃ g : F, v' g ≤ 1 ∧ x = algebraMap F L g} ∪ Set.range b),
      ∃ c : K, O.valuation (z - algebraMap K L c) < 1 := by
    intro z hz
    obtain ⟨c, z', s', hz', -, hs', he⟩ := subringEqAlgebraMap_2 K F L v' hv' π hπ hres O hO' b hb z hz
    refine ⟨c, ?_⟩
    have hSuccIdentity_2 := (hH z' hz').1
    have hv2Impl := congrArg O.valuation he
    rw [map_mul, map_mul, hs', mul_one] at hv2Impl
    rw [hv2Impl]
    calc O.valuation (algebraMap F L π) * O.valuation z'
        ≤ O.valuation (algebraMap F L π) * 1 :=
          mul_le_mul_right ((O.valuation_le_one_iff _).2 hSuccIdentity_2) _
      _ = O.valuation (algebraMap F L π) := mul_one _
      _ < 1 := hWithZeroIdentity_3
  refine ⟨fun y hyO => ?_, hconst, fun y hyO => ?_⟩
  · obtain ⟨z, s, hz, hs, hsvImpl, hysImpl⟩ := hy y hyO
    obtain ⟨-, hDz⟩ := hH z hz
    obtain ⟨-, hDs⟩ := hH s hs
    obtain ⟨hs0, hsi⟩ := hSDistinct_2 s hsvImpl
    have hDy : idealInProof_7 y = (idealInProof_7 z - y * idealInProof_7 s) * s⁻¹ := by
      rw [← hysImpl, Derivation.leibniz, smul_eq_mul, smul_eq_mul, add_sub_cancel_left, mul_comm s,
        mul_assoc, mul_inv_cancel₀ hs0, mul_one]
    rw [hDy]
    exact mul_mem (sub_mem hDz (mul_mem hyO hDs)) hsi
  · obtain ⟨z, s, hz, hs, hsvImpl, hysImpl⟩ := hy y hyO
    obtain ⟨zeroLocusGt, hcz⟩ := hres' z hz
    obtain ⟨cs, hcs⟩ := hres' s hs
    have hcs0 : cs ≠ 0 := by
      rintro rfl
      rw [map_zero, sub_zero, hsvImpl] at hcs
      exact lt_irrefl _ hcs
    refine ⟨zeroLocusGt / cs, ?_⟩
    have hNeInProof : algebraMap K L cs ≠ 0 := (map_ne_zero _).2 hcs0
    have e : algebraMap K L zeroLocusGt / algebraMap K L cs * algebraMap K L cs = algebraMap K L zeroLocusGt :=
      div_mul_cancel₀ _ hNeInProof
    have hkeyImpl : (y - algebraMap K L (zeroLocusGt / cs)) * s =
        (z - algebraMap K L zeroLocusGt) - algebraMap K L (zeroLocusGt / cs) * (s - algebraMap K L cs) := by
      rw [← hysImpl, map_div₀]
      linear_combination -e
    have hOneIdentity_14 := congrArg O.valuation hkeyImpl
    rw [map_mul, hsvImpl, mul_one] at hOneIdentity_14
    rw [hOneIdentity_14]
    refine lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt hcz ?_)
    rw [map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_left' ((O.valuation_le_one_iff _).2 (hconst _))) hcs

theorem idealMemO (K L : Type) [Field K] [Field L] [Algebra K L] (idealInProof_7 : Derivation K L L)
    (ω : Ω[L⁄K]) (hω : ω ∈ regularDifferentials K L) (O : ValuationSubring L)
    (hc : ∀ c : K, algebraMap K L c ∈ O) (hO : ∀ y ∈ O, idealInProof_7 y ∈ O) :
    idealInProof_7.liftKaehlerDifferential ω ∈ O := by
  simp only [regularDifferentials, Submodule.mem_iInf] at hω
  have h := hω O hc
  clear hω
  induction h using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨c, hOneBound_27, u, hUMemO, rfl⟩ := hx
    rw [LinearMap.map_smul, Derivation.liftKaehlerDifferential_comp_D, smul_eq_mul]
    exact mul_mem hOneBound_27 (hO u hUMemO)
  | zero => rw [map_zero]; exact zero_mem O
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | smul a x _ hx =>
    rw [← algebraMap_smul L a x, LinearMap.map_smul, smul_eq_mul]
    exact mul_mem (hc a) hx

theorem genusLeOne (K L : Type) [Field K] [Field L] [Algebra K L] (idealInProof_7 : Derivation K L L)
    (hinj : ∀ ω : Ω[L⁄K], idealInProof_7.liftKaehlerDifferential ω = 0 → ω = 0)
    (hconst : ∀ x : L, (∀ O : ValuationSubring L, (∀ c : K, algebraMap K L c ∈ O) → (∀ y ∈ O, idealInProof_7 y ∈ O) →
      x ∈ O) → ∃ c : K, x = algebraMap K L c) :
    functionFieldGenus K L ≤ 1 := by
  classical
  let φ : regularDifferentials K L →ₗ[K] L :=
    (idealInProof_7.liftKaehlerDifferential.restrictScalars K).comp (regularDifferentials K L).subtype
  have hφ : ∀ ω, φ ω ∈ K ∙ (1 : L) := by
    intro ω
    obtain ⟨c, hc⟩ := hconst _ fun O hc hO => idealMemO K L idealInProof_7 ω ω.2 O hc hO
    rw [Submodule.mem_span_singleton]
    exact ⟨c, by rw [← Algebra.algebraMap_eq_smul_one]; exact hc.symm⟩
  let ψ := φ.codRestrict (K ∙ (1 : L)) hφ
  have hψ : Function.Injective ψ := by
    intro a b hab
    have hab' : idealInProof_7.liftKaehlerDifferential (a : Ω[L⁄K]) = idealInProof_7.liftKaehlerDifferential b :=
      congrArg Subtype.val hab
    apply Subtype.ext
    have h0 := hinj ((a : Ω[L⁄K]) - b) (by rw [map_sub]; exact sub_eq_zero.2 hab')
    exact sub_eq_zero.1 h0
  unfold functionFieldGenus
  calc finrank K (regularDifferentials K L) ≤ finrank K (K ∙ (1 : L)) :=
        LinearMap.finrank_le_finrank_of_injective hψ
    _ ≤ 1 := (finrank_span_singleton one_ne_zero).le

end valuationIdentity_6

theorem irreducibleXPowSubCIrreducibleOf : UniformlyEncardCondition := by
  intro K F _ _ _ _ _ D u v hC hD hu hu0 isIntegralInProof_181 hvImpl ht
  obtain ⟨L, _, _, _, _, a, hfin, hgen, ha, hL⟩ := valuationIdentity_6.finiteDimensionalEqAlgebraMap K F hC u
  obtain ⟨idealInProof_7, hDL⟩ := valuationIdentity_6.idealEqAlgebraMap_3 K F L D
  obtain ⟨t0, ht0Impl, hToAffineEqSubset⟩ := hC.1
  have hDt : idealInProof_7 (algebraMap F L t0) ≠ 0 := by
    rw [hDL]
    intro h
    have h' : D t0 = 0 := (algebraMap F L).injective (by rw [h, map_zero])
    obtain ⟨c, hc⟩ := hD.ker t0 h'
    exact ht0Impl (hc ▸ isAlgebraic_algebraMap c)
  have hinj := valuationIdentity_6.valueEqZero_1271 K F L t0 hToAffineEqSubset idealInProof_7 hDt
  have hK : ∀ (w : Valuation F Γ), PlaceImpl K w → (∃ t, primrecSucc (w t) ≠ 0) → ∀ O : ValuationSubring L,
      (∀ g, algebraMap F L g ∈ O ↔ w g ≤ 1) → (∀ y ∈ O, idealInProof_7 y ∈ O) ∧ O ∈ pointsImpl K L :=
    fun w hw htwImpl O hO => valuationIdentity_6.idealMemPoints K F L D idealInProof_7 hDL u a hC hD hu hu0 isIntegralInProof_181 ha hgen w hw htwImpl O hO
  refine ⟨L, inferInstance, inferInstance, IsScalarTower.toAlgHom K F L, a, hL, ?_,
    fun i => by simpa using ha i, ?_⟩
  · refine valuationIdentity_6.genusLeOne K L idealInProof_7 hinj fun x hx => ?_
    refine valuationIdentity_6.xEqAlgebraMap_5 K F L (fun g hg => hD.const g hg) x fun w hw htwImpl O hO => ?_
    exact hx O (hK w hw htwImpl O hO).2.1 (hK w hw htwImpl O hO).1
  · obtain ⟨O, hO⟩ := valuationIdentity_6.algebraMapIff_46 F L v
    exact ⟨O, (hK v hvImpl ht O hO).2, fun g => by simpa using hO g⟩

end Arithmetic.LevelSeven.ExplicitInequalitiesImpl
