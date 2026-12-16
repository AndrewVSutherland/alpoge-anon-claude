import P.PadicFrobeniusMethod.WeightSupportedMatrices.MonotoneMapIsLocalHom
set_option autoImplicit false
noncomputable section
namespace PureShimura.ChevalleyGroups
open Matrix PureShimura.L
open SubgroupZModCondition (SingleSubmoduleSpanCoprimeData)
variable {n l : ℕ} {H : SingleSubmoduleSpanCoprimeData n l} {R : Type} [CommRing R]
open Decompositions (ProjectiveVarietiesCondition diagonalFMembershipDiagonal StdIsUnitSepKaData subringPadicAlgCl)
variable {ν ρ : Fin l → ℤ} {Λ Λ' : LtImpl l} {S : Set (Fin l → ℤ)} {g g' M : FlipCondition n R} {y d : MatrixMvPolynomialCondition n R} {w w' : diagonalFMembershipDiagonal l}

theorem Std.valueNonneg_61 (σ : Std H) (Λ ρ ν) : ∃ ω ∈ tailIdentity_2 H Λ, ∀ v, ElimInrCondition_2 H ρ Λ v → 0 ≤ ω v ⬝ᵥ ν := by
  obtain ⟨M, hM⟩ := Finite.exists_le fun p : Fin n × Fin n => H.wt p.1 ⬝ᵥ ρ * H.wt p.2 ⬝ᵥ ν
  obtain ⟨_, ⟨ω, h, rfl⟩, valuationBound⟩ := Int.exists_greatest_of_bdd (P := fun z => ∃ ω ∈ tailIdentity_2 H Λ, ∑ a, H.wt a ⬝ᵥ ρ * ω (H.wt a) ⬝ᵥ ν = z)
    ⟨∑ _a : Fin n, M, by
      rintro _ ⟨ω, h, rfl⟩
      exact Finset.sum_le_sum fun a _ => by obtain ⟨b, e⟩ := (σ.rangeMembership h).1 _ ⟨a, rfl⟩; exact e ▸ hM (a, b)⟩ ⟨_, 1, one_mem _, rfl⟩
  refine ⟨ω, h, fun v p => ?_⟩
  obtain ⟨i, rfl⟩ := p.1
  obtain ⟨j, m, μ, c⟩ := σ.existsTop_2 p.evalIffFilter
  have := valuationBound _ ⟨_, mul_mem h (tailIdentityMembership c p.2.1), rfl⟩
  simp only [Module.End.mul_apply, subIdentity_40, map_sub, map_smul, sub_dotProduct, smul_dotProduct, smul_eq_mul, mul_sub,
    Finset.sum_sub_distrib, ← mul_assoc, ← Finset.sum_mul, mul_comm (_ ⬝ᵥ ρ) (_ ⬝ᵥ μ), sub_le_self_iff] at this
  exact (mul_nonneg_iff_of_pos_left (by have := c.sumIdentity_21 ρ; have := mul_pos c.aIdentity p.2.2; omega)).1 this
theorem Std.wIdentity_14 (σ : Std H) (h : ∀ b, w (H.wt b) = w' (H.wt b)) : w = w' := AddEquiv.ext fun v => by
  rw [pi_eq_sum_univ' v, map_sum, map_sum]
  exact Finset.sum_congr rfl fun k _ => by obtain ⟨b, e⟩ := σ.base.1 k; rw [map_zsmul, map_zsmul, ← e, h]
theorem Std.existsBaseDiagonalIdentity (σ : Std H) (hy : y ∈ submoduleInProof_108 H R {0}) : ∃ t, ad H.L R y = ringHomEqSupport H t := by
  choose s hs using σ.base.1
  refine ⟨fun k => ∑ i, y i * H.L.c i (s k) (s k), (diagonalIdentity_10 hy).trans (congrArg _ (funext fun a => ?_))⟩
  simp only [dotProduct, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => (em (H.wt i = 0)).elim (fun f => ?_) fun f => by simp [hy i f]
  obtain ⟨t, ht⟩ := σ.natDegreeNeEval (y := Pi.single i 1) (singleMemSubmodule_3 (S := {0}) f)
  have e : ∀ a, (H.L.c i a a : ℝ) = ∑ k, H.wt a k * t k := fun a => by simpa [derivativeEqCoeff, ringHomEqSupport, dotProduct] using congrFun₂ ht a a
  rw [show H.L.c i a a = ∑ k, H.wt a k * H.L.c i (s k) (s k) from Int.cast_injective (α := ℝ) (by simp [e, hs, Pi.single_apply])]
  simp [Finset.mul_sum, mul_left_comm]
theorem mulMemTop (δ : StdIsUnitSepKaData H R) (hm : MvPolynomialIsHomogeneousCondition H.L g) (e : g * g' = 1) (h : ProjectiveVarietiesCondition H w g) (hw : ∀ b, ∃ a, H.wt a = w (H.wt b))
    (hΛ : ∀ b, H.wt b ∈ Λ → w (H.wt b) ∈ Λ') {k} (hk : k ∈ G H Λ ⊤) : g * k * g' ∈ G H Λ' ⊤ :=
  have e' := mul_eq_one_comm.1 e
  have q : ∀ a b, g * a * g' * (g * b * g') = g * (a * b) * g' := fun a b => by simp only [mul_assoc, ← mul_assoc g' g, e', one_mul]
  Decompositions.submonoidOneIdentity (P := fun k => g * k * g' ∈ G H Λ' ⊤) (fun u _ => gMembership (δ.tor ((hm.mul (Decompositions.logBound_51 u)).mul (hm.fderivIdentity e))
      ((q _ _).trans (by rw [Decompositions.logBoundEqOne, mul_one, e])) (fun a b f => (h.mul (Decompositions.reflInProof (Decompositions.logBoundMemSubring u))).mul (h.fderivIdentity e) a b
        (by simpa [sub_eq_zero] using f)) fun _ => trivial))
    (fun i a b c _ => by
      obtain ⟨j, f⟩ := hw i
      rw [h.conj hm a f, mul_assoc, e, mul_one]
      exact leSupRightMvPolynomialMem (f ▸ (map_ne_zero_iff w w.injective).2 a) (f ▸ hΛ i b) trivial) (fun a b c d => q a b ▸ mul_mem c d) hk
theorem diagonalMemSubmodule_3 (h : M - diagonal d ∈ submoduleInProof_7 H R (Bp ρ)) (k : ℕ) : M ^ k - diagonal d ^ k ∈ submoduleInProof_7 H R (Bp ρ) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show M ^ (k + 1) - diagonal d ^ (k + 1) = (M ^ k - diagonal d ^ k) * (M - diagonal d) + (M ^ k - diagonal d ^ k) * diagonal d +
      diagonal d ^ k * (M - diagonal d) by rw [pow_succ, pow_succ]; noncomm_ring]
    exact add_mem (add_mem (mulMemSubmodule ih h fun v a w b => (add_pos a b).trans_eq (add_dotProduct v w ρ).symm)
      (mulMemSubmodule ih (diagonalMemSubmodule (S := {0}) rfl d) (by rintro v a _ rfl; rwa [add_zero])))
      (mulMemSubmodule (diagonal_pow d k ▸ diagonalMemSubmodule (S := {0}) rfl _) h (by rintro _ rfl v a; rwa [zero_add]))
theorem isNilpotentInProof_6 (h : M ∈ submoduleInProof_7 H R (Bp ρ)) : IsNilpotent M := by
  have h0 : M ∈ submoduleInProof_7 H R (mvPolynomialInProof_3 Set.univ ρ 0) := monotoneInProof_6 h fun _ a => ⟨trivial, a⟩
  have : ∀ k, M ^ (k + 1) ∈ submoduleInProof_7 H R (mvPolynomialInProof_3 Set.univ ρ k) := fun k => by
    induction k with
    | zero => rwa [zero_add, pow_one]
    | succ k ih => rw [pow_succ]; exact mulLeMax_3 (S := Set.univ) (j := k) (k := 0) (fun _ _ _ _ => trivial) ih h0
  obtain ⟨k, hk⟩ := Finite.exists_le fun p : Fin n × Fin n => ((H.wt p.1 - H.wt p.2) ⬝ᵥ ρ).toNat
  exact ⟨k + 1, Matrix.ext fun a b => this k a b fun c => c.2.not_ge (Int.toNat_le.1 (hk (a, b)))⟩
theorem subMemSubmodule_6 (r : subringPadicAlgCl H ⊤ ρ) (hy : y ∈ submoduleInProof_108 H R (addSubgroupLam ρ)) : ∃ h ∈ submoduleInProof_108 H R {0}, y - h ∈ submoduleInProof_108 H R (Bp ρ) := by
  obtain ⟨v, a, b, c⟩ := vMemSubmodule_4 (H := H) {0} y
  refine ⟨v, a, neg_sub v y ▸ neg_mem fun i f => (em (H.wt i = 0)).elim (fun e => b i (not_not.2 e)) fun e => ?_⟩
  exact sub_mem (c _ hy) hy i fun t => f (lt_of_le_of_ne t (r i e trivial).symm : 0 < H.wt i ⬝ᵥ ρ)
theorem TwoFamGenSymData.yMemSubmodule_23 [IsReduced R] (γ : TwoFamGenSymData H R) (r : subringPadicAlgCl H ⊤ ρ) (hy : y ∈ submoduleInProof_108 H R (addSubgroupLam ρ)) (h : IsNilpotent (ad H.L R y)) : y ∈ submoduleInProof_108 H R (Bp ρ) := by
  obtain ⟨v, a, b⟩ := subMemSubmodule_6 r hy
  obtain ⟨k, hk⟩ := h
  have := submoduleMembership_7 b
  rw [subIdentity, diagonalIdentity_10 a] at this
  rwa [γ.inj ((diagonalIdentity_10 a).trans (diagonal_eq_zero.2 (funext fun s => IsNilpotent.eq_zero ⟨k, by
    simpa [hk, diagonal_pow] using diagonalMemSubmodule_3 this k s s (by simp [Bp])⟩))), sub_zero] at b
theorem TwoFamGenSymData.yEqZero_13 [IsReduced R] (γ : TwoFamGenSymData H R) (hy : y ∈ submoduleInProof_108 H R {0}) (h : IsNilpotent (ad H.L R y)) : y = 0 :=
  γ.inj ((diagonalIdentity_10 hy).trans (diagonal_eq_zero.2 (funext fun s => IsNilpotent.eq_zero (h.imp fun k hk => by
    simpa [diagonalIdentity_10 hy, diagonal_pow] using congrFun₂ hk s s))))
theorem TwoFamGenSymData.supportIdentity (γ : TwoFamGenSymData H R) (h : ∀ a, -H.wt a ∉ S → (PureShimura.isKillingDistinct H.L R *ᵥ y) a = 0) : y ∈ submoduleInProof_108 H R S := by
  obtain ⟨v, v1, v2, -⟩ := vMemSubmodule_4 (H := H) S y
  rwa [← sub_eq_zero.1 (mulVec_injective_of_isUnit ((isUnit_iff_isUnit_det _).2 γ.isKillingDistinct) (a₂ := 0) (funext fun a => ?_) : v - y = 0)]
  rw [mulVec_zero, Pi.zero_apply]
  exact (em _).elim (fun f => submatrixEqMul v2 (not_not.2 f)) fun f => by rw [mulVec_sub, Pi.sub_apply, submatrixEqMul v1 f, h a f, sub_zero]
theorem detIdentity_3 (hm : MvPolynomialIsHomogeneousCondition H.L g) (e : g * g' = 1) (v y : MatrixMvPolynomialCondition n R) : (g *ᵥ v) ⬝ᵥ isKillingDistinct H.L R *ᵥ y = v ⬝ᵥ isKillingDistinct H.L R *ᵥ g' *ᵥ y := by
  conv_rhs => rw [← hm.isKillingDistinct e, mulVec_mulVec, mul_assoc, e, mul_one, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]
theorem isNilpotentInProof_14 (hm : MvPolynomialIsHomogeneousCondition H.L g) (e : g * g' = 1) (h : IsNilpotent (ad H.L R y)) : IsNilpotent (ad H.L R (g *ᵥ y)) :=
  h.imp fun k hk => by rw [← mul_one (_ ^ k), ← e, ← mul_assoc, ← (SemiconjBy.pow_right (hm y) k).eq, hk, mul_zero, zero_mul]
variable (H R) in
def subalgebraInProof_8 : Prop := ∀ (f : Fin l → Fin n) a b k, (H.wt a - H.wt b ᵥ* of fun j => H.wt (f j)) k ≠ 0 →
  IsUnit (((H.wt a - H.wt b ᵥ* of fun j => H.wt (f j)) k : ℤ) : R)
theorem ringHomEqP : ∃ c : ℕ, ∀ c' : ℕ, c ≤ c' → ∀ (R : Type) [CommRing R], IsUnit (c'.factorial : R) → subalgebraInProof_8 H R :=
  (Finite.exists_le fun p : (Fin l → Fin n) × Fin n × Fin n × Fin l =>
    ((H.wt p.2.1 - H.wt p.2.2.1 ᵥ* of fun j => H.wt (p.1 j)) p.2.2.2).natAbs).imp fun _ h _ e _ _ u f a b k z =>
      isUnitIdentity u z ((h (f, a, b, k)).trans e)

variable {k : Type} [Field k] {g g' : FlipCondition n k}
theorem TwoFamGenSymData.polynomialIdentity_26 (γ : TwoFamGenSymData H k) {W : Submodule k (MatrixMvPolynomialCondition n k)} {y} (h : ∀ v, (∀ w ∈ W, w ⬝ᵥ PureShimura.isKillingDistinct H.L k *ᵥ v = 0) → y ⬝ᵥ PureShimura.isKillingDistinct H.L k *ᵥ v = 0) :
    y ∈ W := (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff W y).1 fun f hf => by
  obtain ⟨v, hvImpl⟩ := mulVec_surjective_iff_isUnit.2 ((isUnit_iff_isUnit_det _).2 γ.isKillingDistinct) fun i => f (Pi.single i 1)
  have : ∀ w, w ⬝ᵥ PureShimura.isKillingDistinct H.L k *ᵥ v = f w := fun w => by
    conv_rhs => rw [pi_eq_sum_univ' w, map_sum]
    simp only [hvImpl, dotProduct, map_smul, smul_eq_mul]
  exact this y ▸ h v fun w a => (this w).trans ((Submodule.mem_dualAnnihilator f).1 hf w a)
theorem StdIsUnitSepData.existsMatrix_34 (γ : StdIsUnitSepData H k) (μ : subalgebraInProof_8 H k) (hm : MvPolynomialIsHomogeneousCondition H.L g) (e : g * g' = 1) (p : g' ∈ intermediateFieldAlgebraicClosure H k {0}) :
    ∃ V : Matrix (Fin l) (Fin l) ℤ, ∀ a b, g a b ≠ 0 → H.wt a = H.wt b ᵥ* V := by
  choose s hs using γ.hasFDerivAtIdentity.base.1
  choose f hf using fun j => Decompositions.valueNeZero_27 e (s j)
  refine ⟨of fun j => H.wt (f j), fun a b h => sub_eq_zero.1 (funext fun i => by_contra fun z => (μ f a b i z).ne_zero ?_)⟩
  obtain ⟨y, hy⟩ := γ.valuationBound_6 (singleIdentity_22 (Pi.single i 1))
  obtain ⟨t, ht⟩ := γ.hasFDerivAtIdentity.existsBaseDiagonalIdentity (p y fun _ => γ.valueEqZero_7 (hy ▸ submoduleMembership_24 _))
  have q : ∀ a b, g a b ≠ 0 → (H.wt a i : k) = ∑ j, H.wt b j * t j := fun a b h => mul_left_cancel₀ h (by
    have := congrFun₂ (hm (g' *ᵥ y)) a b
    rw [mulVec_mulVec, e, one_mulVec, ← hy, ht, ringHomEqSupport, ringHomEqSupport, mul_diagonal, diagonal_mul, dotProduct_single_one] at this
    exact (mul_comm _ _).trans this.symm)
  simp [vecMul, dotProduct, q a b h, q _ _ (hf _), hs, Pi.single_apply]
theorem StdIsUnitSepData.optionEquivLeftEqZero (γ : StdIsUnitSepData H k) (μ : subalgebraInProof_8 H k) (hm : MvPolynomialIsHomogeneousCondition H.L g) (e : g * g' = 1) (p : g ∈ intermediateFieldAlgebraicClosure H k {0}) (p' : g' ∈ intermediateFieldAlgebraicClosure H k {0}) : ∃ w, ProjectiveVarietiesCondition H w g := by
  obtain ⟨V, h⟩ := γ.existsMatrix_34 μ hm e p'
  obtain ⟨V', h'⟩ := γ.existsMatrix_34 μ (hm.fderivIdentity e) (mul_eq_one_comm.1 e) p
  have v : V' * V = 1 := Matrix.ext fun i j => by
    obtain ⟨a, ha⟩ := γ.hasFDerivAtIdentity.base.1 i
    obtain ⟨b, -, hb⟩ := Finset.exists_ne_zero_of_sum_ne_zero ((Matrix.mul_apply.symm.trans (congrFun₂ e a a)).trans_ne (by simp))
    have := h a b (left_ne_zero_of_mul hb)
    rw [h' b a (right_ne_zero_of_mul hb), vecMul_vecMul, ha, single_one_vecMul] at this
    exact (congrFun this j).symm.trans (by simp [Pi.single_apply, one_apply, eq_comm])
  exact ⟨⟨⟨(· ᵥ* V), (· ᵥ* V'), fun a => by simp [mul_eq_one_comm.1 v], fun a => by simp [v]⟩, fun a b => add_vecMul V a b⟩,
    fun a b f => by_contra fun z => f (h a b z)⟩
theorem TwoFamGenSymData.subMemSubmodule_9 (γ : TwoFamGenSymData H k) (r : subringPadicAlgCl H ⊤ ρ) {Q P : Submodule k (MatrixMvPolynomialCondition n k)} (nlImpl : ∀ z ∈ Q, IsNilpotent (ad H.L k z))
    (o' : ∀ v, (∀ w ∈ Q, w ⬝ᵥ PureShimura.isKillingDistinct H.L k *ᵥ v = 0) → v ∈ P) {h} (h0 : h ∈ submoduleInProof_108 H k {0}) : ∃ y, y - h ∈ submoduleInProof_108 H k (Bp ρ) ∧ y ∈ P := by
  have o : ∀ v, (∀ w ∈ submoduleInProof_108 H k (Bp ρ), w ⬝ᵥ PureShimura.isKillingDistinct H.L k *ᵥ v = 0) → v ∈ submoduleInProof_108 H k (addSubgroupLam ρ) := fun v a => γ.supportIdentity fun b c => by
    simpa using a _ (singleMemSubmodule_3 (b := b) (by simpa [addSubgroupLam, Bp] using c))
  obtain ⟨z, a, y, b, c⟩ := Submodule.mem_sup.1 (γ.polynomialIdentity_26 (y := h) (W := submoduleInProof_108 H k (Bp ρ) ⊔ submoduleInProof_108 H k (addSubgroupLam ρ) ⊓ P) fun v hvImpl => by
      obtain ⟨p, p1, q, q1Impl, rfl⟩ := Submodule.mem_sup.1 (γ.polynomialIdentity_26 (y := v) (W := submoduleInProof_108 H k (Bp ρ) ⊔ Q)
        fun t ht => (traceIdentityTraceMulCommEq _ _).trans (hvImpl t (Submodule.mem_sup_right ⟨o t fun w a => ht w (Submodule.mem_sup_left a),
          o' _ fun w a => ht _ (Submodule.mem_sup_right a)⟩)))
      have p2 : p ∈ submoduleInProof_108 H k (addSubgroupLam ρ) := fun i a => p1 i fun b => a (le_of_lt b : 0 ≤ H.wt i ⬝ᵥ ρ)
      have := add_mem p1 (γ.yMemSubmodule_23 r ((add_mem_cancel_left p2).1
        (o _ fun w a => hvImpl w (Submodule.mem_sup_left a))) (nlImpl q q1Impl))
      exact Finset.sum_eq_zero fun a _ => (em (H.wt a = 0)).elim (fun c => mul_eq_zero_of_right _ (submatrixEqMul this (by simp [c, Bp])))
        fun c => mul_eq_zero_of_left (h0 a c) _)
  exact ⟨y, by rw [← c, sub_add_cancel_right]; exact neg_mem a, b.2⟩
theorem TwoFamGenSymData.ncardCard (γ : TwoFamGenSymData H k) (r : subringPadicAlgCl H ⊤ ρ) (hm : MvPolynomialIsHomogeneousCondition H.L g) (e : g * g' = 1) {h} (h0 : h ∈ submoduleInProof_108 H k {0}) :
    ∃ y, y - h ∈ submoduleInProof_108 H k (Bp ρ) ∧ g' *ᵥ y ∈ submoduleInProof_108 H k (addSubgroupLam ρ) :=
  γ.subMemSubmodule_9 r (Q := (submoduleInProof_108 H k (Bp ρ)).map g.mulVecLin) (P := (submoduleInProof_108 H k (addSubgroupLam ρ)).comap g'.mulVecLin)
    (by rintro _ ⟨q, a, rfl⟩; exact isNilpotentInProof_14 hm e (isNilpotentInProof_6 (submoduleMembership_7 a))) (fun v a => γ.supportIdentity fun b c => by
      rw [← single_one_dotProduct b (_ *ᵥ _)]
      exact (detIdentity_3 hm e _ v).symm.trans (a _ ⟨_, singleMemSubmodule_3 (b := b) (by simpa [addSubgroupLam, Bp] using c), rfl⟩)) h0
theorem StdIsUnitSepData.mvPolynomialMembership_22 (γ : StdIsUnitSepData H k) (μ : subalgebraInProof_8 H k) (r : subringPadicAlgCl H ⊤ ρ) (hm : MvPolynomialIsHomogeneousCondition H.L g) (e : g * g' = 1) (p : g' ∈ intermediateFieldAlgebraicClosure H k Λ)
    (p' : g' ∈ intermediateFieldAlgebraicClosure H k (Λ : Set _)ᶜ) : ∃ u ∈ mvPolynomialInProof_6 H Λ ⊤ ρ, ∃ u' ∈ mvPolynomialInProof_6 H Λ ⊤ ρ, ∃ w, ProjectiveVarietiesCondition H w (u * g * u') := by
  obtain ⟨h, d, hd, h0, d1, -⟩ := γ.idealMemAdjoin
  obtain ⟨y0Impl, x1, x2Impl⟩ := γ.ncardCard r hm e h0
  obtain ⟨y, powBoundInProof_2, powBoundInProof_8, -⟩ := vMemSubmodule_4 (H := H) Λ y0Impl
  have z0 : ∀ {h : MatrixMvPolynomialCondition n k}, h ∈ submoduleInProof_108 H k {0} → h ∈ submoduleInProof_108 H k Λ := fun a b c => a b fun f => c (f ▸ zero_mem Λ)
  have maxInProof := p y powBoundInProof_2
  have y2 : g' *ᵥ y ∈ submoduleInProof_108 H k (addSubgroupLam ρ) := fun a f => (em (H.wt a ∈ Λ)).elim (fun t => by
    rw [← sub_add_cancel y y0Impl, mulVec_add, Pi.add_apply, x2Impl a f, p' _ powBoundInProof_8 a (not_not.2 t), add_zero]) (maxInProof a)
  obtain ⟨u, u1, primrecGtUnpair⟩ := γ.valuationIdentity_10 (Λ := Λ) (ν := ρ) (y := y) hd h0 (fun a f => d1 a (vNeZero f)) fun a f => (em (H.wt a ∈ Λ)).elim (fun t => by
    rw [← sub_add_sub_cancel y y0Impl, Pi.add_apply, x1 a fun b => f ⟨t, b⟩, powBoundInProof_8 a (not_not.2 t), add_zero]) (sub_mem powBoundInProof_2 (z0 h0) a)
  obtain ⟨u', wittVector, u4, hNLeT_2⟩ := γ.invInv u1
  have m1 := (γ.lamIff.1 u1).1.mul hm
  have e1 := Decompositions.mulEqOne_6 u4 e
  have hRLeY : (u * g) *ᵥ g' *ᵥ y = h := by rw [mulVec_mulVec, mul_assoc, e, mul_one, primrecGtUnpair]
  generalize g' *ᵥ y = y at y2 hRLeY maxInProof
  obtain ⟨h', a1, a2⟩ := subMemSubmodule_6 r y2
  obtain ⟨t, ht⟩ := γ.hasFDerivAtIdentity.existsBaseDiagonalIdentity a1
  have d2 : ∀ a, 0 < H.wt a ⬝ᵥ ρ → IsUnit ((fun j => (H.wt a j : k)) ⬝ᵥ t) := fun a f => by
    have st : ∀ v ∈ submoduleInProof_108 H k {v | H.wt a ⬝ᵥ ρ ≤ v ⬝ᵥ ρ}, (ad H.L k y).mulVecLin v ∈ submoduleInProof_108 H k {v | H.wt a ⬝ᵥ ρ ≤ v ⬝ᵥ ρ} := fun v b =>
      submoduleMembership_10 (submoduleMembership_7 y2) b fun p c q f => (le_add_of_nonneg_of_le c f).trans_eq (add_dotProduct p q ρ).symm
    obtain ⟨⟨v, v1⟩, v2⟩ := LinearMap.injective_iff_surjective.1 ((injective_iff_map_eq_zero ((ad H.L k y).mulVecLin.restrict st)).2
      fun v z => Subtype.ext (by
        have z1Impl := m1.colIdentity y v
        rw [show ad H.L k y *ᵥ v.1 = 0 from congrArg Subtype.val z, mulVec_zero, hRLeY, hd] at z1Impl
        have z2Impl : (u * g) *ᵥ v.1 ∈ submoduleInProof_108 H k {0} := fun b c => (d1 b c).mul_right_eq_zero.1 ((mulVec_diagonal _ _ b).symm.trans (congrFun z1Impl b).symm)
        have powMemAddSubmonoid := γ.yEqZero_13 z2Impl (isNilpotentInProof_14 m1 e1 (isNilpotentInProof_6 (ρ := ρ) (submoduleMembership_7 fun b c => v.2 b fun p => c (f.trans_le p))))
        rw [← one_mulVec v.1, ← mul_eq_one_comm.1 e1, ← mulVec_mulVec, powMemAddSubmonoid, mulVec_zero]; rfl)) ⟨_, singleMemSubmodule_3 (b := a) (le_refl (H.wt a ⬝ᵥ ρ))⟩
    have := submoduleMembership_10 (S'' := {v | H.wt a ⬝ᵥ ρ < v ⬝ᵥ ρ}) (submoduleMembership_7 a2) v1
      (fun p c q f => (lt_add_of_pos_of_le c f).trans_eq (add_dotProduct p q ρ).symm) a (lt_irrefl (H.wt a ⬝ᵥ ρ))
    rw [subIdentity, sub_mulVec, show ad H.L k y *ᵥ v = Pi.single a 1 from congrArg Subtype.val v2, ht, ringHomEqSupport, Pi.sub_apply, mulVec_diagonal,
      Pi.single_eq_same, sub_eq_zero] at this
    exact IsUnit.of_mul_eq_one _ this.symm
  obtain ⟨v, v1, v2⟩ := γ.valuationIdentity_10 (Λ := Λ) (ν := ρ) (y := y) ht a1 (fun a f => d2 a f.2) fun a f =>
    (em (H.wt a ∈ Λ)).elim (fun t => a2 a fun b => f ⟨t, b⟩) (sub_mem maxInProof (z0 a1) a)
  obtain ⟨v', v3, gLePow, isDedekindDomainHeightOneSpectrum⟩ := γ.invInv v1
  have prodEqMul := m1.mul (γ.lamIff.1 v3).1
  have e2 := Decompositions.mulEqOne_6 e1 isDedekindDomainHeightOneSpectrum
  have q := prodEqMul h'
  rw [← v2, mulVec_mulVec, mul_assoc _ v' v, isDedekindDomainHeightOneSpectrum, mul_one, hRLeY, v2, ht, hd, ringHomEqSupport] at q
  have q' := congrArg (fun M => v * (g' * u') * M * (v * (g' * u'))) q
  simp only [← mul_assoc (v * (g' * u')) (u * g * v'), mul_eq_one_comm.1 e2, one_mul] at q'
  rw [mul_assoc _ (diagonal d * _), mul_assoc (diagonal d), e2, mul_one] at q'
  have d0 : ∀ a, H.wt a = 0 → d a = 0 := fun a f => by
    obtain ⟨s, hs⟩ := γ.hasFDerivAtIdentity.existsBaseDiagonalIdentity h0
    simp [congrFun (diagonal_injective (hd.symm.trans hs)) a, f, dotProduct]
  refine ⟨u, u1, v', v3, γ.optionEquivLeftEqZero μ prodEqMul e2 (mulIff_4.2 fun a b p f => (d1 a p).mul_right_eq_zero.1 ?_) (mulIff_4.2 fun a b p f => ?_)⟩
  · simpa [show H.wt b = 0 from f, dotProduct, -mul_eq_zero] using (congrFun₂ q a b).symm
  · have := congrFun₂ q' a b
    rw [mul_diagonal, diagonal_mul, d0 b f, mul_zero] at this
    refine (IsUnit.mul_right_eq_zero ?_).1 this
    obtain ⟨j, _, _, c⟩ := γ.hasFDerivAtIdentity.existsTop_2 p
    exact (r a p trivial).lt_or_gt.elim (fun z => by simpa [c.existsCharZeroIsAlgClosed, dotProduct] using d2 j (by simpa [c.existsCharZeroIsAlgClosed] using z)) (d2 a)
theorem StdIsUnitSepData.submoduleMatrixInvInvMem (γ : StdIsUnitSepData H k) (δ : StdIsUnitSepKaData H k) (hg : g ∈ G H Λ ⊤) (h : ProjectiveVarietiesCondition H w g) : padicIntIffValuation w ∈ tailIdentity_2 H Λ := by
  obtain ⟨u, a, s, ⟨b, w', c, d⟩, u', f, e⟩ := γ.submonoidEqMul (Decompositions.baseElim γ.hasFDerivAtIdentity) (Decompositions.baseElim γ.hasFDerivAtIdentity) hg
  obtain ⟨v, v1, -, v2⟩ := γ.invInv a
  obtain rfl := δ.statement_eq_proof_type (γ.submoduleBound_2 hg).1 (by simpa only [map_zero] using h.aevalIff_3 0) b c v1 f (by rw [e, ← mul_assoc, ← mul_assoc, v2, one_mul])
  rwa [γ.hasFDerivAtIdentity.wIdentity_14 (w := w) (w' := w') fun b => ?_]
  obtain ⟨a, ha⟩ := Decompositions.valueNeZero_27 (γ.mulEqOne hg).choose_spec.2.1 b
  exact (not_not.1 (mt (h a b) ha)).symm.trans (not_not.1 (mt (c a b) ha))

end PureShimura.ChevalleyGroups
