import P.PadicFrobeniusMethod.FrobeniusEigenvalues.CenterInvariant

set_option autoImplicit false
noncomputable section
namespace PureShimura.BinaryPolynomialImpl.SubgroupTopCondition_3
open Matrix Finset PureShimura.SpecialPointFrobenius PureShimura.L PureShimura.BinaryPolynomialImpl.A Polynomial
open PadicFrobenius (DetTopCondition_2)
open PadicFrobenius.H (cardEqNatDegree idealSpan_3 degreeOfEqMinpoly)
open E (snocLast)
section
variable {n m : ℕ} {R : Type} [Field R] [CharZero R] {L : LieLattice n} {L' : LieLattice m} {v : MatrixMvPolynomialCondition n R}
abbrev idealSpan_2 (R : Type) [Field R] [CharZero R] (A : Matrix (Fin m) (Fin n) ℚ) : Matrix (Fin m) (Fin n) R := A.map (Rat.castHom R)
theorem rankIdentity (h : ∀ φ : R →ₗ[ℚ] ℚ, φ ∘ v = 0) : v = 0 :=
  _root_.funext fun i => (Module.forall_dual_apply_eq_zero_iff ℚ _).1 fun φ => congrFun (h φ) i
theorem castHomIdentity_2 (φ : R →ₗ[ℚ] ℚ) (A : Matrix (Fin m) (Fin n) ℚ) (v : MatrixMvPolynomialCondition n R) : φ ∘ (idealSpan_2 R A *ᵥ v) = A *ᵥ (φ ∘ v) := _root_.funext fun i => by
  simp [mulVec, dotProduct, ← Rat.smul_def]
theorem idealSpanSubIffEq (φ : R →ₗ[ℚ] ℚ) (v : MatrixMvPolynomialCondition n R) (a : MatrixMvPolynomialCondition n ℚ) : φ ∘ (ad L R v *ᵥ polynomialMvPolynomial_3 R a) = ad L ℚ (φ ∘ v) *ᵥ a := by
  rw [mulVecDotProductEq, mulVecDotProductEq _ a, ← castHomIdentity_2, idealSpan_2, subIff_2]
  exact _root_.funext fun _ => map_neg φ _
theorem idealSpanIdentity_12 (A : Matrix (Fin m) (Fin n) ℚ) (a : MatrixMvPolynomialCondition n ℚ) : idealSpan_2 R A *ᵥ polynomialMvPolynomial_3 R a = polynomialMvPolynomial_3 R (A *ᵥ a) := (mapMulVecFIffEq (Rat.castHom R) A a).symm
theorem mapSumFinsuppIdentityEq {A B : Matrix (Fin m) (Fin n) R} (h : ∀ a, A *ᵥ polynomialMvPolynomial_3 R a = B *ᵥ polynomialMvPolynomial_3 R a) : A = B := Matrix.ext fun i j => by
  simpa [mulVec, dotProduct, polynomialMvPolynomial_3, Pi.single_apply, apply_ite] using congrFun (h (Pi.single j 1)) i
theorem addIdentity_550 (a b : MatrixMvPolynomialCondition n ℚ) : polynomialMvPolynomial_3 R (a + b) = polynomialMvPolynomial_3 R a + polynomialMvPolynomial_3 R b := _root_.funext fun _ => Rat.cast_add _ _
theorem idealSpanIdentity_21 {α : Matrix (Fin m) (Fin n) ℚ} (h : ∀ x, α * ad L ℚ x = ad L' ℚ (α *ᵥ x) * α) (v : MatrixMvPolynomialCondition n R) :
    idealSpan_2 R α * ad L R v = ad L' R (idealSpan_2 R α *ᵥ v) * idealSpan_2 R α := mapSumFinsuppIdentityEq fun a => sub_eq_zero.1 (rankIdentity fun φ => by
  rw [← mulVec_mulVec, ← mulVec_mulVec, idealSpanIdentity_12, show ∀ a b : MatrixMvPolynomialCondition m R, φ ∘ (a - b) = φ ∘ a - φ ∘ b from fun _ _ =>
    _root_.funext fun _ => map_sub φ _ _, castHomIdentity_2, idealSpanSubIffEq, idealSpanSubIffEq, castHomIdentity_2, mulVec_mulVec, h, mulVec_mulVec, sub_self])
theorem valuationIffSubring (v : MatrixMvPolynomialCondition n R) : ∃ ω : MatrixMvPolynomialCondition n R →ₗ[R] R, v ≠ 0 → ∀ t s, ad L R t *ᵥ v = s • v → ω t = s := by
  by_cases h : v = 0
  · exact ⟨0, fun k => (k h).elim⟩
  obtain ⟨j, k⟩ := Function.ne_iff.1 h
  exact ⟨(v j)⁻¹ • LinearMap.proj j ∘ₗ (-(ad L R v).mulVecLin), fun _ t s e => by
    show (v j)⁻¹ * (-(ad L R v *ᵥ t)) j = s
    rw [← mulVecDotProductEq, e, Pi.smul_apply, smul_eq_mul, mul_comm, mul_inv_cancel_right₀ k]⟩
end
variable {D D' : Dt} {U V 𝔱 : CoeffConstantZeroCondition D.n} {x y : MatrixMvPolynomialCondition D.n ℝ} {δ : FlipCondition D.n ℚ} {v w : MatrixMvPolynomialCondition D.n ℂ}
theorem mulIdentity_123 (h : U ≤ D.cenImpl V) : V ≤ D.cenImpl U := fun a p => cenIff.2 fun b q => by rw [mulVecDotProductEq, cenIff.1 (h q) a p, neg_zero]
theorem cenBound_2 (a : U ≤ D.cenImpl U) (b : V ≤ D.cenImpl V) (c : U ≤ D.cenImpl V) : U ⊔ V ≤ D.cenImpl (U ⊔ V) :=
  sup_le (mulIdentity_123 (sup_le a (mulIdentity_123 c))) (mulIdentity_123 (sup_le c b))
theorem subCen : D.Sub (D.cenImpl U) := fun a p b q => cenIff.2 fun c r => by
  rw [arithmeticEqMvPolynomial, cenIff.1 p c r, cenIff.1 q c r, valueEqZero, zero_mulVec, mulVec_zero, add_zero]
theorem integralBoundBound_2 (h : U ≤ V) : integralBound U ≤ integralBound V := fun _ p => toCMemIntegralBound.2 fun φ => h (toCMemIntegralBound.1 p φ)
theorem integralBoundMembership_12 {a} (h : a ∈ U) : polynomialMvPolynomial_3 ℂ a ∈ integralBound U := Submodule.subset_span ⟨a, h, rfl⟩
theorem integralBoundIdentity_2 : integralBound (U ⊔ V) ≤ integralBound U ⊔ integralBound V := integralBoundLeLinearMap fun _ h => by
  obtain ⟨a, p, b, q, rfl⟩ := Submodule.mem_sup.1 h
  exact addIdentity_550 (R := ℂ) a b ▸ Submodule.add_mem_sup (integralBoundMembership_12 p) (integralBoundMembership_12 q)
theorem valueEqZero_374 (h : U ≤ D.cenImpl V) (a : v ∈ integralBound V) (b : w ∈ integralBound U) : ad D.L ℂ v *ᵥ w = 0 :=
  integralBoundLeLinearMap (W := LinearMap.ker (ad D.L ℂ v).mulVecLin) (fun c p => rankIdentity fun φ => (idealSpanSubIffEq φ v c).trans (cenIff.1 (h p) _ (toCMemIntegralBound.1 a φ))) b
theorem commuteInProof_23 (h : ad D.L ℂ v *ᵥ w = 0) : Commute (ad D.L ℂ v) (ad D.L ℂ w) := sub_eq_zero.1 (by rw [← mulIdentity_3, h, valueEqZero])
theorem rangeIdentity_27 (h : D.aevalEqPolynomial U = ⊥) : U ≤ D.cenImpl U := fun a p => cenIff.2 fun b q => h.le (Submodule.subset_span ⟨b, q, a, p, rfl⟩)
theorem diagonalIdentity_2 (mt : DetTopCondition_2 D 𝔱 x) : D.FiniteDimensionalStarCondition x :=
  have l : D.subDep x ≤ 𝔱 := sInf_le mt.1.2
  ⟨mt.1.1, Submodule.span_eq_bot.2 (by rintro _ ⟨a, p, b, q, rfl⟩; exact (mt.2 b).1 (l q) a (l p))⟩
def HsInProof (x : MatrixMvPolynomialCondition D.n ℝ) (W : subringInProof_5 D.n ℂ) : Prop := W ≤ integralBound (D.subDep x) ∧ ∀ (ι : Type) [Fintype ι] (m : ι → ℚ) (w : ι → MatrixMvPolynomialCondition D.n ℂ)
  (ω : ι → MatrixMvPolynomialCondition D.n ℂ →ₗ[ℂ] ℂ), (∀ i, m i ≠ 0 → w i ≠ 0 ∧ ∀ z ∈ integralBound (D.subDep x), ad D.L ℂ z *ᵥ w i = ω i z • w i) →
    W ≤ LinearMap.ker (∑ i, (m i : ℂ) • ω i) → integralBound (D.subDep x) ≤ LinearMap.ker (∑ i, (m i : ℂ) • ω i)
theorem equivFinSubgroupZMod {W} (c : D.FiniteDimensionalStarCondition x) (h : IntegralBoundSubDepCondition x W) : HsInProof x W := ⟨h.1, fun ι _ m w ω a b z p => by
  let e := (Fintype.equivFin {i // m i ≠ 0}).symm
  obtain ⟨d, A, -, d0, q, -⟩ := AdelicGaloisAction.existsElimInl (fun j => m (e j)) (fun j => m (e j))
  have k : ∀ z, ∑ j, A j * ω (e j) z = d * (∑ i, (m i : ℂ) • ω i) z := fun z => by
    rw [LinearMap.sum_apply, mul_sum]
    refine Fintype.sum_of_injective (fun j => (e j).1) (Subtype.val_injective.comp e.injective) _ _ (fun i r => ?_) fun j => ?_
    · simp [show m i = 0 from by_contra fun s => r ⟨e.symm ⟨i, s⟩, by simp⟩]
    · have : (A j : ℂ) = d * m (e j) := by exact_mod_cast (congrFun q j : (A j : ℚ) = d * m (e j))
      rw [this, mul_assoc]; rfl
  have idealEqTop : zzImpl x = D.subDep x := inf_eq_left.2 (rangeIdentity_27 c.2)
  have := h.2 _ A _ _ (fun j => idealEqTop ▸ a _ (e j).2) (fun z p => by
    rw [k, sup_le b (integralBoundLeLinearMap fun a r => by rw [c.2.le r]; exact (_root_.funext fun _ => Rat.cast_zero : polynomialMvPolynomial_3 ℂ 0 = 0) ▸ zero_mem _) p.2, mul_zero]) z (idealEqTop ▸ p)
  exact (mul_eq_zero.1 ((k z).symm.trans this)).resolve_left (Nat.cast_ne_zero.2 d0.ne')⟩
theorem both {l : ℕ} [Fact l.Prime] (logLeNatAbs : EncArrCondition) (P : valuationSubringInProof l) (univPiFinset : AdelicGaloisAction.ArithmeticActionSpanBoundCondition) (fin : MvPolynomialEvalCondition_4) {C : D.BaseBaseIsAlgebraicYData} {C' : D'.BaseBaseIsAlgebraicYData} {k k' : snocLast} {y'}
    (h : C.subalgebraInProof k y) (h' : C'.subalgebraInProof k' y') {W} (H : ∀ σ g X g' X', subgroupInProof_3 C y σ g X → subgroupInProof_3 C' y' σ g' X' → P.j ∘ X' ∈ canonicalHeights_2 C' k' y' P → P.j ∘ X ∈ W) :
    canonicalHeights_2 C k y P ≤ W := by
  obtain ⟨E, f, a, b⟩ := deep logLeNatAbs P univPiFinset fin h'
  have := h.2.1
  rw [← canonicalHeightsIdentity_8 logLeNatAbs P (le_sup_left : k ≤ k ⊔ E)]
  refine canonicalHeightsLeDegree.2 fun σ g X s r => ?_
  obtain ⟨g', X', r'⟩ := b σ fun c p => s c ((le_sup_right : E ≤ k ⊔ E) p)
  exact H σ g X g' X' r r' (canonicalHeightsLeDegree.1 le_rfl σ g' X' (fun c p => s c ((le_sup_right : E ≤ k ⊔ E) (a p))) r')
def diagonalFMembership (π : FlipCondition D.n ℂ) : Prop := π * π = π ∧ ∀ σ : valuationSubringArithmeticAction, (π.map σ)ᵀ * isKillingDistinct D.L ℂ = isKillingDistinct D.L ℂ * (π.map σ).map (starRingEnd ℂ)
theorem fieldIdentity (sep : PolynomialNatDegreeCondition) (auImpl : DetMatrixCondition_2) (mt : DetTopCondition_2 D 𝔱 x) : ∃ (S : Finset ℂ) (f : ℂ → FlipCondition D.n ℂ) (ω : ℂ → MatrixMvPolynomialCondition D.n ℂ →ₗ[ℂ] ℂ) (r : ℂ → ℕ),
    ∑ b ∈ S, f b = 1 ∧ (∀ b ∈ S, f b ≠ 0 ∧ 0 < r b ∧ (f b).trace = r b ∧ ∀ t ∈ integralBound 𝔱, ad D.L ℂ t * f b = ω b t • f b ∧
      f b * ad D.L ℂ t = ω b t • f b) ∧ ∀ T ⊆ S, diagonalFMembership (∑ b ∈ T, f b) ∧ ∀ Z, (∀ b ∈ T, ∀ c ∈ S, c ∉ T → ∃ t ∈ integralBound 𝔱, ω b t ≠ ω c t ∧
        Commute Z (ad D.L ℂ t)) → Commute (∑ b ∈ T, f b) Z := by
  obtain ⟨δ, sp, -⟩ := sep D 𝔱 x mt
  obtain ⟨ω, _, hω⟩ := tor mt sp
  have K := PadicFrobenius.H.aevalEqZeroOfDvdAevalEqZeroMinpoly sp.2.2.1
  have fx : ∀ (R : Type) [Field R] [CharZero R] (t : MatrixMvPolynomialCondition D.n R), (∀ φ : R →ₗ[ℚ] ℚ, φ ∘ t ∈ 𝔱) → idealSpan_2 R δ *ᵥ t = t := fun R _ _ t p =>
    sub_eq_zero.1 (rankIdentity fun φ => (_root_.funext fun _ => map_sub φ _ _ : _ = φ ∘ _ - φ ∘ t).trans (by
      rw [castHomIdentity_2, sp.1.2.2 _ (p φ), sub_self]))
  have nm := (auImpl D x mt.1.1 δ sp.1.1.1 sp.1.2.1 (fx ℝ x (toRMemSubmodule.1 mt.1.2.2))).2.2.1
  have hm : MvPolynomialIsHomogeneousCondition D.L (idealSpan_3 ℂ δ) := idealSpanIdentity_21 sp.1.1.1
  have e1 : ∀ b, idealSpan_3 ℂ δ * degreeOfEqMinpoly (cardEqNatDegree δ) δ b = b • degreeOfEqMinpoly (cardEqNatDegree δ) δ b := fun b => Matrix.ext_iff_mulVec.2 fun v => by
    rw [← mulVec_mulVec, K.mulEqDiagonal_2, smul_mulVec]
  have e2 : ∀ b ∈ cardEqNatDegree δ, ∀ c ∈ cardEqNatDegree δ, degreeOfEqMinpoly (cardEqNatDegree δ) δ b * degreeOfEqMinpoly (cardEqNatDegree δ) δ c = if b = c then degreeOfEqMinpoly (cardEqNatDegree δ) δ c else 0 := fun b p c q =>
    Matrix.ext_iff_mulVec.2 fun v => by
      rw [← mulVec_mulVec]
      split_ifs with s
      · exact PadicFrobenius.H.vIdentity_14 p (s ▸ K.mulEqDiagonal_2 _ v)
      · exact (PadicFrobenius.H.aevalIdentity_77 (K.mulEqDiagonal_2 c v) _).trans (by
          rw [coe_aeval_eq_eval, show eval c _ = 0 from Lagrange.eval_basis_of_ne (v := id) s q, zero_smul, zero_mulVec])
  have e3Impl : ∀ b ∈ cardEqNatDegree δ, ∀ t ∈ integralBound 𝔱, ad D.L ℂ t * degreeOfEqMinpoly (cardEqNatDegree δ) δ b = ω b t • degreeOfEqMinpoly (cardEqNatDegree δ) δ b ∧
      degreeOfEqMinpoly (cardEqNatDegree δ) δ b * ad D.L ℂ t = ω b t • degreeOfEqMinpoly (cardEqNatDegree δ) δ b := fun b p t q => by
    have c : Commute (ad D.L ℂ t) (degreeOfEqMinpoly (cardEqNatDegree δ) δ b) := Algebra.commute_of_mem_adjoin_singleton_of_commute (aeval_mem_adjoin_singleton ℂ _)
      ((hm t).trans (by rw [show idealSpan_3 ℂ δ *ᵥ t = t from fx ℂ t (toCMemIntegralBound.1 q)])).symm
    rw [← c.eq, and_self]
    exact Matrix.ext_iff_mulVec.2 fun v => by rw [← mulVec_mulVec, (hω b p).1 t q _ (K.mulEqDiagonal_2 b v), smul_mulVec]
  have cut : ∀ {p q : ℂ → FlipCondition D.n ℂ} {Z : FlipCondition D.n ℂ}, ∑ b ∈ cardEqNatDegree δ, p b = 1 → ∑ b ∈ cardEqNatDegree δ, q b = 1 → ∀ T ⊆ cardEqNatDegree δ,
      (∀ b ∈ T, ∀ c ∈ cardEqNatDegree δ, c ∉ T → p b * Z * q c = 0 ∧ p c * Z * q b = 0) → (∑ b ∈ T, p b) * Z = Z * ∑ b ∈ T, q b :=
    fun {p q Z} a a' T s h => by
      rw [← mul_one (_ * Z), ← a', ← sum_sdiff s, mul_add, ← one_mul (Z * _), ← a, ← sum_sdiff s, add_mul, ← mul_assoc, ← mul_assoc,
        add_left_inj, sum_mul _ _ Z, sum_mul _ _ Z, sum_mul_sum, sum_mul_sum, sum_eq_zero fun b u => sum_eq_zero fun c w =>
          (h b u c (mem_sdiff.1 w).1 (mem_sdiff.1 w).2).1, sum_eq_zero fun c w => sum_eq_zero fun b u =>
          (h b u c (mem_sdiff.1 w).1 (mem_sdiff.1 w).2).2]
  have z0 : ∀ {a b : ℂ} {Y : FlipCondition D.n ℂ}, a ≠ b → a • Y = b • Y → Y = 0 := fun n e => by_contra fun h => n (smul_left_injective ℂ h e)
  refine ⟨cardEqNatDegree δ, _, ω, fun b => Module.finrank ℂ (LinearMap.range (toLin' (degreeOfEqMinpoly (cardEqNatDegree δ) δ b))), K.ackMembership, fun b p => ?_, fun T s =>
    ⟨⟨?_, fun σ => ?_⟩, fun Z h => cut K.ackMembership K.ackMembership T s fun b p c q n => ?_⟩⟩
  · obtain ⟨v, v0, e⟩ := PadicFrobenius.H.idealSpanIdentity_3 p
    have i := PadicFrobenius.H.vIdentity_14 p e
    refine ⟨fun z => v0 (by rw [← i, z, zero_mulVec]), Module.finrank_pos_iff_exists_ne_zero.2 ⟨⟨v, v, i⟩, fun z =>
      v0 (congrArg Subtype.val z)⟩, ?_, e3Impl b p⟩
    rw [← trace_toLin'_eq]
    exact (LinearMap.IsIdempotentElem.isProj_range _ ((toLin'_mul _ _).symm.trans (by rw [e2 b p b p, if_pos rfl]))).trace
  · rw [sum_mul_sum]
    exact sum_congr rfl fun b p => (sum_congr rfl fun c q => e2 b (s p) c (s q)).trans (by rw [sum_ite_eq, if_pos p])
  · have mp : ∀ τ : ℂ →+* ℂ, ∑ b ∈ cardEqNatDegree δ, τ.mapMatrix (degreeOfEqMinpoly (cardEqNatDegree δ) δ b) = 1 ∧ ∀ b, idealSpan_3 ℂ δ * τ.mapMatrix (degreeOfEqMinpoly (cardEqNatDegree δ) δ b) =
        τ b • τ.mapMatrix (degreeOfEqMinpoly (cardEqNatDegree δ) δ b) := fun τ => ⟨by rw [← map_sum, K.ackMembership, map_one], fun b => by
      rw [← show τ.mapMatrix (idealSpan_3 ℂ δ) = idealSpan_3 ℂ δ from Matrix.ext fun _ _ => map_ratCast τ _, ← map_mul, e1]
      exact Matrix.ext fun _ _ => map_mul τ _ _⟩
    obtain ⟨a1, a2⟩ := mp σ
    obtain ⟨b1Impl, b2Impl⟩ := mp ((starRingEnd ℂ).comp σ)
    have o := hm.isKillingDistinct (g' := idealSpan_3 ℂ δ⁻¹) (by rw [← map_mul, mul_nonsing_inv _ sp.1.2.1.isUnit, map_one])
    have k : ∀ b, ∀ c ∈ cardEqNatDegree δ, b ≠ c → ((σ : ℂ →+* ℂ).mapMatrix (degreeOfEqMinpoly (cardEqNatDegree δ) δ b))ᵀ * isKillingDistinct D.L ℂ *
        ((starRingEnd ℂ).comp σ).mapMatrix (degreeOfEqMinpoly (cardEqNatDegree δ) δ c) = 0 := fun b c q n => z0 (σ.injective.ne n) (by
      have u : σ c * starRingEnd ℂ (σ c) = 1 := by rw [Complex.mul_conj', nm _ (onePointSubfield_5 σ (rangeIff_3.1 q))]; simp
      conv_rhs => rw [← o, ← mul_assoc, ← mul_assoc, ← transpose_mul, mul_assoc, a2, b2Impl, transpose_smul, smul_mul_assoc, mul_smul_comm,
        smul_smul]
      rw [show σ c * ((starRingEnd ℂ).comp σ) c = 1 from u, one_smul, smul_mul_assoc]; rfl)
    have := cut (p := fun b => ((σ : ℂ →+* ℂ).mapMatrix (degreeOfEqMinpoly (cardEqNatDegree δ) δ b))ᵀ) (by rw [← transpose_sum, a1, transpose_one]) b1Impl T s
      fun b p c q n => ⟨k b c q fun e => n (e ▸ p), k c b (s p) fun e => n (e ▸ p)⟩
    rwa [← transpose_sum, ← map_sum, ← map_sum] at this
  · obtain ⟨t, m, d, z⟩ := h b p c q n
    have k : ∀ b ∈ cardEqNatDegree δ, ∀ c ∈ cardEqNatDegree δ, ω b t ≠ ω c t → degreeOfEqMinpoly (cardEqNatDegree δ) δ b * Z * degreeOfEqMinpoly (cardEqNatDegree δ) δ c = 0 := fun b p c q d => z0 d (by
      rw [← mul_smul_comm (ω c t), ← (e3Impl c q t m).1, ← mul_assoc, mul_assoc _ Z (ad D.L ℂ t), z.eq, ← mul_assoc, (e3Impl b p t m).2,
        smul_mul_assoc, smul_mul_assoc])
    exact ⟨k b (s p) c q d, k c q b (s p) d.symm⟩

end PureShimura.BinaryPolynomialImpl.SubgroupTopCondition_3
