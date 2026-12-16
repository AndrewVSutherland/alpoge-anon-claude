module
public import P.EffectiveFunctionFields.EffectiveCommutativeAlgebra.EtaleCoordinates
public import P.EffectiveFunctionFields.EffectiveCommutativeAlgebra.EvalEqPderiv

@[expose] public section

noncomputable section
namespace Arithmetic.EffectiveAlgebra.KerSquareLiftMkPderivTheory
open MvPolynomial

variable {K ι κ μ ν : Type} [Field K] [CharZero K] [Fintype ι] [Fintype κ] [Fintype μ] [Fintype ν]

theorem dNeMvPolynomial_2 {σ : Type} (Q : MvPolynomial σ ℚ) :
    ∃ D : ℕ, D ≠ 0 ∧ ∃ Q' : MvPolynomial σ ℤ, mvPolynomialInProof_39 ℚ Q' = D • Q := by
  induction Q using MvPolynomial.induction_on with
  | C a =>
    refine ⟨a.den, a.den_ne_zero, C a.num, ?_⟩
    rw [map_C, nsmul_eq_mul, ← map_natCast (C : ℚ →+* MvPolynomial σ ℚ), ← C_mul]
    congr 1
    simp [mul_comm, Rat.mul_den_eq_num]
  | add p q hp hq =>
    obtain ⟨D₁, h₁, P₁, e₁⟩ := hp
    obtain ⟨D₂, h₂, P₂, e₂⟩ := hq
    refine ⟨D₁ * D₂, mul_ne_zero h₁ h₂, D₂ • P₁ + D₁ • P₂, ?_⟩
    rw [map_add, map_nsmul, map_nsmul, e₁, e₂, smul_smul, smul_smul, smul_add, mul_comm D₂ D₁]
  | mul_X p i hp =>
    obtain ⟨D, hD, P, e⟩ := hp
    exact ⟨D, hD, P * X i, by rw [map_mul, e, map_X, smul_mul_assoc]⟩

theorem qMemIdeal {σ ν' : Type} (v : σ → K) (G : ν' → MvPolynomial σ ℤ) (n : ℕ)
    (hn : n ≠ 0) (hgen : ∀ Q ∈ evalEqZero_4 v, ∃ a : ℕ, n ^ a • Q ∈ Ideal.span (Set.range G))
    (Q : MvPolynomial σ ℚ) (hQ : aeval v Q = 0) : Q ∈ Ideal.span (Set.range fun i => mvPolynomialInProof_39 ℚ (G i)) := by
  obtain ⟨D, hD, Q', hQ'⟩ := dNeMvPolynomial_2 Q
  have h₁ : Q' ∈ evalEqZero_4 v := by
    rw [RingHom.mem_ker]
    have := congrArg (aeval v) hQ'
    rw [mvPolynomialInProof_39, ← algebraMap_int_eq, aeval_map_algebraMap, map_nsmul, hQ, smul_zero] at this
    exact this
  obtain ⟨a, ha⟩ := hgen Q' h₁
  have h₂ := Ideal.mem_map_of_mem (mvPolynomialInProof_39 ℚ) ha
  rw [Ideal.map_span, ← Set.range_comp, map_nsmul, hQ', smul_smul] at h₂
  have hNeInProof : ((n ^ a * D : ℕ) : ℚ) ≠ 0 := by exact_mod_cast mul_ne_zero (pow_ne_zero _ hn) hD
  have h₃ := Ideal.mul_mem_left _ (C ((n ^ a * D : ℕ) : ℚ)⁻¹) h₂
  rwa [nsmul_eq_mul, ← mul_assoc, ← map_natCast (C : ℚ →+* MvPolynomial σ ℚ), ← C_mul, inv_mul_cancel₀ hNeInProof, C_1,
    one_mul] at h₃

theorem mvPolynomialMemRingHom {A B : Type} [CommRing A] [CommRing B] [Algebra A B]
    [Algebra.FormallySmooth A B] (f : MvPolynomial κ A →ₐ[A] B) (hf : Function.Surjective f) :
    ∃ U : κ → MvPolynomial κ A, (∀ t, U t ∈ RingHom.ker f.toRingHom) ∧ ∀ Q ∈ RingHom.ker f.toRingHom,
      Q - ∑ t, pderiv t Q * U t ∈ RingHom.ker f.toRingHom ^ 2 := by
  obtain ⟨g, hg⟩ := (Algebra.FormallySmooth.iff_split_surjection f hf).mp inferInstance
  choose p hp using fun t => Ideal.Quotient.mk_surjective (g (X t |> f))
  have hfp : ∀ t, f (p t) = f (X t) := fun t => by
    rw [← AlgHom.kerSquareLift_mk, hp t]
    exact congrArg (fun φ : B →ₐ[A] B => φ (f (X t))) hg
  refine ⟨fun t => X t - p t, fun t => by simp [RingHom.mem_ker, hfp], fun Q hQ => ?_⟩
  have h₁ : aeval p Q ∈ RingHom.ker f.toRingHom ^ 2 := by
    rw [← Ideal.Quotient.eq_zero_iff_mem]
    have e₁ : (Ideal.Quotient.mkₐ A (RingHom.ker f.toRingHom ^ 2)).comp (aeval p) = g.comp f := by
      ext t
      simp only [AlgHom.comp_apply, aeval_X, Ideal.Quotient.mkₐ_eq_mk, hp]
    have := congrArg (fun φ => φ Q) e₁
    simp only [AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk] at this
    have hQ' : f Q = 0 := hQ
    rw [this, hQ', map_zero]
  have hspanImpl : Ideal.span (Set.range fun t => X t - p t) ≤ RingHom.ker f.toRingHom := by
    rw [Ideal.span_le]
    rintro _ ⟨t, rfl⟩
    simp [RingHom.mem_ker, hfp]
  have h₂ := Ideal.pow_right_mono hspanImpl 2 (Arithmetic.MatrixConditionSubmonoidSingleData.aevalMemIdeal_4 (fun t => X t - p t) Q)
  have e₂ : (fun t => X t - (X t - p t)) = p := by funext t; ring
  rw [e₂] at h₂
  have := Ideal.sub_mem _ h₁ h₂
  rwa [sub_sub_cancel] at this

omit [Fintype ι] in
theorem mvPolynomialEqPderiv_3 (w : ι → K) (z : κ → K) (F : μ → MvPolynomial (κ ⊕ ι) ℤ)
    (h : ν → MvPolynomial ι ℤ) (n₁ n₂ : ℕ) (hn₁ : n₁ ≠ 0) (hn₂ : n₂ ≠ 0)
    (hF : ∀ j, F j ∈ evalEqZero_4 (Sum.elim z w))
    (hElimMembership_2 : ∀ Q ∈ evalEqZero_4 (Sum.elim z w), ∃ a : ℕ, n₁ ^ a • Q ∈ Ideal.span (Set.range F))
    (hPowMemIdeal : ∀ Q ∈ evalEqZero_4 w, ∃ a : ℕ, n₂ ^ a • Q ∈ Ideal.span (Set.range h))
    (hs : Algebra.FormallySmooth (subalgebraInProof_16 w) (Algebra.adjoin (subalgebraInProof_16 w) (Set.range z))) :
    ∃ (e : κ → μ → MvPolynomial (κ ⊕ ι) ℚ) (c : μ → μ → μ → MvPolynomial (κ ⊕ ι) ℚ)
      (d : μ → ν → MvPolynomial (κ ⊕ ι) ℚ), ∀ j, mvPolynomialInProof_39 ℚ (F j) =
        ∑ t, pderiv (Sum.inl t) (mvPolynomialInProof_39 ℚ (F j)) * ∑ k, e t k * mvPolynomialInProof_39 ℚ (F k) +
          ∑ l, ∑ k, c j l k * (mvPolynomialInProof_39 ℚ (F l) * mvPolynomialInProof_39 ℚ (F k)) + ∑ i, d j i * mvPolynomialInProof_39 ℚ (rename Sum.inr (h i)) := by
  classical
  set A := subalgebraInProof_16 w
  let B := Algebra.adjoin A (Set.range z)
  let onePoint_3 : κ → B := fun t => ⟨z t, Algebra.subset_adjoin ⟨t, rfl⟩⟩
  let hToOverEqSpecIdentity : ι → A := fun i => ⟨w i, Algebra.subset_adjoin ⟨i, rfl⟩⟩
  let f : MvPolynomial κ A →ₐ[A] B := aeval onePoint_3
  have hfK : ∀ Q, (f Q : K) = aeval z Q := fun Q =>
    congrArg (fun φ : MvPolynomial κ A →ₐ[A] K => φ Q) (MvPolynomial.comp_aeval (f := onePoint_3) B.val)
  have hf : Function.Surjective f := by
    intro b
    have hb : (b : K) ∈ (aeval z : MvPolynomial κ A →ₐ[A] K).range := by
      rw [← Algebra.adjoin_range_eq_range_aeval]; exact b.2
    obtain ⟨Q, hQ⟩ := hb
    exact ⟨Q, Subtype.ext ((hfK Q).trans hQ)⟩
  obtain ⟨U, hUI, hU⟩ := mvPolynomialMemRingHom f hf
  set I := RingHom.ker f.toRingHom with hI
  let π : MvPolynomial (κ ⊕ ι) ℚ →+* MvPolynomial κ A := eval₂Hom (C.comp (algebraMap ℚ A)) (Sum.elim X fun i => C (hToOverEqSpecIdentity i))
  have hPderivIdentity_3 : ∀ t Q, π (pderiv (Sum.inl t) Q) = pderiv t (π Q) := fun t Q =>
    Arithmetic.MatrixConditionSubmonoidSingleData.evalEqPderiv (algebraMap ℚ A) hToOverEqSpecIdentity t Q
  have hK0Membership : ∀ Q, (f (π Q) : K) = aeval (Sum.elim z w) Q := by
    intro Q
    have : (B.val.toRingHom.comp f.toRingHom).comp π = (aeval (Sum.elim z w)).toRingHom := by
      apply MvPolynomial.ringHom_ext
      · intro r
        simp [π, f]
      · rintro (t | i)
        · simp [π, f, onePoint_3]
        · simp [π, f, hToOverEqSpecIdentity]
    exact congrArg (fun φ => φ Q) this
  let φ : MvPolynomial ι ℚ →+* A := (aeval hToOverEqSpecIdentity).toRingHom
  have hOneIdentity_17 : ∀ P, (φ P : K) = aeval w P := fun P =>
    congrArg (fun ψ : MvPolynomial ι ℚ →ₐ[ℚ] K => ψ P) (MvPolynomial.comp_aeval (f := hToOverEqSpecIdentity) A.val)
  have hasCompactSupportInProof_6 : Function.Surjective φ := by
    intro a
    have ha : (a : K) ∈ (aeval w : MvPolynomial ι ℚ →ₐ[ℚ] K).range := by
      rw [← Algebra.adjoin_range_eq_range_aeval]; exact a.2
    obtain ⟨P, hP⟩ := ha
    exact ⟨P, Subtype.ext ((hOneIdentity_17 P).trans hP)⟩
  have hSumAlgEquivIdentity : π = (map φ).comp (sumAlgEquiv ℚ κ ι).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro r
      change eval₂Hom _ _ (C r) = map φ (sumAlgEquiv ℚ κ ι (C r))
      rw [eval₂Hom_C, RingHom.comp_apply, sumAlgEquiv_C_inl, map_C]
      congr 1
      exact (aeval_C hToOverEqSpecIdentity r).symm
    · rintro (t | i)
      · simp [π, sumAlgEquiv_X_inl]
      · simp [π, φ, sumAlgEquiv_X_inr]
  have hSurjectiveEqIdeal : Function.Surjective π := by
    rw [hSumAlgEquivIdentity]
    exact (MvPolynomial.map_surjective φ hasCompactSupportInProof_6).comp (sumAlgEquiv ℚ κ ι).surjective
  set HsImpl : Ideal (MvPolynomial (κ ⊕ ι) ℚ) := Ideal.span (Set.range fun i => mvPolynomialInProof_39 ℚ (rename Sum.inr (h i)))
  have hkerImpl : RingHom.ker π ≤ HsImpl := by
    intro Q hQ
    rw [RingHom.mem_ker, hSumAlgEquivIdentity, RingHom.comp_apply] at hQ
    have h₁ : sumAlgEquiv ℚ κ ι Q ∈ RingHom.ker (map φ : MvPolynomial κ _ →+* MvPolynomial κ A) := hQ
    rw [MvPolynomial.ker_map] at h₁
    have hle : RingHom.ker φ ≤ Ideal.comap (C : MvPolynomial ι ℚ →+* MvPolynomial κ (MvPolynomial ι ℚ))
        (Ideal.comap (sumAlgEquiv ℚ κ ι).symm HsImpl) := by
      intro P hP
      have hP' : P ∈ Ideal.span (Set.range fun i => mvPolynomialInProof_39 ℚ (h i)) :=
        qMemIdeal w h n₂ hn₂ hPowMemIdeal P (by rw [← hOneIdentity_17]; simpa using hP)
      refine (Ideal.span_le.mpr ?_) hP'
      rintro _ ⟨i, rfl⟩
      have e₁ : (sumAlgEquiv ℚ κ ι).symm (C (mvPolynomialInProof_39 ℚ (h i))) = mvPolynomialInProof_39 ℚ (rename Sum.inr (h i)) := by
        rw [AlgEquiv.symm_apply_eq, map_rename]
        exact (AlgHom.congr_fun (sumAlgEquiv_comp_rename_inr (R := ℚ) (S₁ := κ) (S₂ := ι)) _).symm
      change (sumAlgEquiv ℚ κ ι).symm (C (mvPolynomialInProof_39 ℚ (h i))) ∈ HsImpl
      rw [e₁]
      exact Ideal.subset_span ⟨i, rfl⟩
    have h₂ := (Ideal.map_le_iff_le_comap.mpr hle) h₁
    simpa using h₂
  set Fs : Ideal (MvPolynomial (κ ⊕ ι) ℚ) := Ideal.span (Set.range fun k => mvPolynomialInProof_39 ℚ (F k))
  set aaImpl := Ideal.comap π I
  have haaImpl : aaImpl ≤ Fs := by
    intro Q hQ
    refine qMemIdeal (Sum.elim z w) F n₁ hn₁ hElimMembership_2 Q ?_
    have hQ' : f (π Q) = 0 := hQ
    rw [← hK0Membership, hQ']
    rfl
  have hFI : ∀ j, mvPolynomialInProof_39 ℚ (F j) ∈ aaImpl := by
    intro j
    change f (π (mvPolynomialInProof_39 ℚ (F j))) = 0
    apply Subtype.ext
    rw [hK0Membership, mvPolynomialInProof_39, ← algebraMap_int_eq, aeval_map_algebraMap]
    exact hF j
  choose Ũ sumAlgEquivInProof_2 using fun t => hSurjectiveEqIdeal (U t)
  have hSumAlgEquiv_2 : ∀ t, Ũ t ∈ Fs := fun t => haaImpl (by change π (Ũ t) ∈ I; rw [sumAlgEquivInProof_2]; exact hUI t)
  choose e he using fun t => Ideal.mem_span_range_iff_exists_fun.mp (hSumAlgEquiv_2 t)
  set Ps : Ideal (MvPolynomial (κ ⊕ ι) ℚ) :=
    Ideal.span (Set.range fun p : μ × μ => mvPolynomialInProof_39 ℚ (F p.1) * mvPolynomialInProof_39 ℚ (F p.2))
  have hsq : aaImpl ^ 2 ≤ Ps := by
    rw [pow_two, Ideal.mul_le]
    intro r hr s hs'
    obtain ⟨a, rfl⟩ := Ideal.mem_span_range_iff_exists_fun.mp (haaImpl hr)
    obtain ⟨b, rfl⟩ := Ideal.mem_span_range_iff_exists_fun.mp (haaImpl hs')
    rw [Finset.sum_mul_sum]
    refine Ideal.sum_mem _ fun l _ => Ideal.sum_mem _ fun k _ => ?_
    rw [show a l * mvPolynomialInProof_39 ℚ (F l) * (b k * mvPolynomialInProof_39 ℚ (F k)) =
      (a l * b k) * (mvPolynomialInProof_39 ℚ (F l) * mvPolynomialInProof_39 ℚ (F k)) by ring]
    exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨(l, k), rfl⟩)
  have hmapImpl : Ideal.map π aaImpl = I := Ideal.map_comap_of_surjective π hSurjectiveEqIdeal I
  have hj : ∀ j, ∃ (c : μ → μ → MvPolynomial (κ ⊕ ι) ℚ) (d : ν → MvPolynomial (κ ⊕ ι) ℚ),
      mvPolynomialInProof_39 ℚ (F j) = ∑ t, pderiv (Sum.inl t) (mvPolynomialInProof_39 ℚ (F j)) * ∑ k, e t k * mvPolynomialInProof_39 ℚ (F k) +
        ∑ l, ∑ k, c l k * (mvPolynomialInProof_39 ℚ (F l) * mvPolynomialInProof_39 ℚ (F k)) + ∑ i, d i * mvPolynomialInProof_39 ℚ (rename Sum.inr (h i)) := by
    intro j
    set R := mvPolynomialInProof_39 ℚ (F j) - ∑ t, pderiv (Sum.inl t) (mvPolynomialInProof_39 ℚ (F j)) * Ũ t with hR
    have hMem_36 : π R ∈ I ^ 2 := by
      have := hU _ (hFI j)
      simpa [hR, map_sub, map_sum, map_mul, hPderivIdentity_3, sumAlgEquivInProof_2] using this
    have hR' : R ∈ aaImpl ^ 2 ⊔ RingHom.ker π := by
      rw [RingHom.ker_eq_comap_bot, ← Ideal.comap_map_of_surjective π hSurjectiveEqIdeal, Ideal.map_pow, hmapImpl]
      exact hMem_36
    have hR'' : R ∈ Ps ⊔ HsImpl := sup_le_sup hsq hkerImpl hR'
    obtain ⟨y, hy, y', hy', hyyImpl⟩ := Submodule.mem_sup.mp hR''
    obtain ⟨c, rfl⟩ := Ideal.mem_span_range_iff_exists_fun.mp hy
    obtain ⟨d, rfl⟩ := Ideal.mem_span_range_iff_exists_fun.mp hy'
    refine ⟨fun l k => c (l, k), d, ?_⟩
    rw [← Fintype.sum_prod_type' (f := fun l k => c (l, k) * (mvPolynomialInProof_39 ℚ (F l) * mvPolynomialInProof_39 ℚ (F k)))]
    simp_rw [he]
    rw [add_assoc, hyyImpl, hR]
    ring
  choose c d hcd using hj
  exact ⟨e, c, d, hcd⟩

end Arithmetic.EffectiveAlgebra.KerSquareLiftMkPderivTheory
