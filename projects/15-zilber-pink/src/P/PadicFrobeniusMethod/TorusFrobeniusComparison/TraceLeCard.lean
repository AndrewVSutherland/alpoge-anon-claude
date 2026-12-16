import P.PadicFrobeniusMethod.TorusFrobeniusComparison.AutSmulMulSmulComm

set_option autoImplicit false
noncomputable section
namespace PureShimura.PadicEtaleCharts.GMemOfEqOfMemTheory
open Matrix PadicFrobenius PadicFrobenius.FrobeniusMatrices
open SubgroupZModCondition (SingleSubmoduleSpanCoprimeData)
open Lie (IsUnitCondition)
open ChevalleyGroups (G submoduleInProof_7 StdIsUnitSepData)
open Ideal (span)
open Ideal.Quotient (mk)
variable {n l p c k : ℕ} {H : SingleSubmoduleSpanCoprimeData n l} {μ : Fin l → ℤ} {Λ : ChevalleyGroups.LtImpl l} {A B : Type} [CommRing A] [CommRing B] {g g' g'' : FlipCondition n A}
variable {m : ℕ} {R : Type} [CommRing R] {φ : A →+* A} {u u' : FlipCondition n A}

theorem ringHomCompAssoc_3 {a : HasDerivAtCondition n m R} {ψ : B →+* B} {x : R →+* A} (h : repEqZero p H a φ x g) (f : A →+* B) (e : f.comp φ = ψ.comp f) :
    repEqZero p H a ψ (f.comp x) (g.map f) := by
  obtain ⟨Y, ⟨h1, q, h2, h3⟩, rfl⟩ := h
  rw [repEqZero, ← RingHom.comp_assoc x f ψ, ← e]
  refine ⟨Y.map f, ⟨fun r => Set.mem_of_eq_of_mem (map_sub f _ _).symm (pm f (h1 r)), fun J => f (q J), fun J => by simpa using congrArg f (h2 J),
    fun k => (h3 k).mono fun N h i j => ?_⟩, Matrix.map_mul⟩
  simpa [Matrix.sum_apply] using MvPowerSeriesSliceCondition.powMembership_12 (pm f) (h i j)
theorem gIdentity_4 (d : IsUnit u.det) (e : g * u = g' * u) : g = g' := ((isUnit_iff_isUnit_det _).2 d).mul_right_cancel e
theorem matrixSumIdentityEq (d : KillKillData A) (x : MatrixMvPolynomialCondition n A) : (ad H.L A x).map d = ad H.L A (d ∘ x) := Matrix.ext fun i j => by
  simp [sumIdentity_18, mul_comm]
theorem contDiffAtEqDeriv (γ : StdIsUnitSepData H A) (a : IsUnitCondition H.L g) (d : KillKillData A) : ∃ y, g⁻¹ * g.map d = ad H.L A y := γ.toTwoFamGenSymData.valuationBound_6 fun i => by
  have v := analyticAtGtDet (topIff_2.2 a)
  have z : d ∘ (Pi.single i 1 : MatrixMvPolynomialCondition n A) = 0 := funext fun j => by by_cases e : j = i <;> simp [e]
  have y : d ∘ (g *ᵥ Pi.single i 1) = g.map d *ᵥ Pi.single i 1 := funext fun j => by simp
  have := congrArg (·.map d) (a.2 (Pi.single i 1))
  simp only [totalDegreeEqAeval_4, matrixSumIdentityEq, z, y, L.valueEqZero, mul_zero, add_zero] at this
  rw [← mulVec_mulVec, L.MvPolynomialIsHomogeneousCondition.singleIdentity_3 (isAlgebraicValuation (topIff_2.2 a)).1.2 (nonsing_inv_mul _ v), mul_assoc, mul_assoc, this,
    L.MvPolynomialIsHomogeneousCondition.singleIdentity_3 a.2 (mul_nonsing_inv _ v), mul_add, mul_assoc, mul_assoc, nonsing_inv_mul_cancel_left _ _ v, add_sub_cancel_right]
theorem expLen (γ : StdIsUnitSepData H A) (w : ∀ i, |H.wt i ⬝ᵥ μ| ≤ 1) {b : HasDerivAtCondition n m A} (o : b.SubringLamCondition p H μ ⊤)
    (ch : ∀ (x : A →+* A) (d : KillKillData A) f, d (x f) = ∑ i, x (b.d i f) * d (x (b.t i))) (a : IsUnitCondition H.L g) (f : AddSubgroupMonoEqZeroOfNegEqZeroOf H μ g)
    (wn : submoduleInProof_38 p H μ ⊤ g') (e : CommuteIsHomogeneousCondition b.φ b.G g' g) : ∃ A', HasDerivAtCondition.SubringLamCondition p H μ ⊤ ⟨b.t, b.d, A', b.φ, g'⟩ ∧
      ∀ (x : A →+* A) d, MvPowerSeriesLiftCondition H b ⟨b.t, b.d, A', b.φ, g'⟩ d x x (g.map x) := by
  have v := analyticAtGtDet (topIff_2.2 a)
  choose y hy using fun i => contDiffAtEqDeriv γ a (b.d i)
  have E : ∀ i, g.map (b.d i) + g * ad H.L A (b.A i) = ad H.L A (g *ᵥ (y i + b.A i)) * g := fun i => by
    rw [← a.2, L.addIdentity_2, ← hy, mul_add, mul_nonsing_inv_cancel_left _ _ v]
  have submoduleFrame : ∀ (x : A →+* A) d, MvPowerSeriesLiftCondition H b ⟨b.t, b.d, fun i => g *ᵥ (y i + b.A i), b.φ, g'⟩ d x x (g.map x) := fun x d => by
    have : (g.map x).map d = ∑ j, d (x (b.t j)) • (g.map (b.d j)).map x := Matrix.ext fun r s => by
      rw [Matrix.sum_apply]; exact (ch x d _).trans (Finset.sum_congr rfl fun _ _ => mul_comm _ _)
    rw [MvPowerSeriesLiftCondition, this, L.sumIdentity_2, L.sumIdentity_2, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    have := congrArg (·.map x) (E j)
    simp only [Matrix.map_add _ (map_add x), Matrix.map_mul, ← algebraMapIdentity_2] at this
    rw [L.matrixMapSmulEq, L.matrixMapSmulEq, mul_smul_comm, smul_mul_assoc, ← smul_add]
    exact congrArg _ this
  refine ⟨fun i => g *ᵥ (y i + b.A i), ⟨o.pad, o.etaleLam, o.dt, fun _ _ _ => trivial, fun i j => congrFun (sub_eq_zero.1 (γ.toTwoFamGenSymData.inj
    (y := b.d i ∘ (g *ᵥ (y j + b.A j)) - b.d j ∘ (g *ᵥ (y i + b.A i)) - _) ?_)), ?_, fun i => gIdentity_4 v ?_, wn⟩, submoduleFrame⟩
  · rw [L.subIdentity, L.subIdentity, L.mulIdentity_3, ← matrixSumIdentityEq, ← matrixSumIdentityEq, sub_eq_zero]
    refine gIdentity_4 v (idealAddSubmonoid_2 (fun x => sub_eq_zero.1 ((Derivation.commutator_apply x).symm.trans ((ch (.id A) _ x).trans
      (Finset.sum_eq_zero fun r _ => ?_)))) (E i) (E j) ?_)
    · simp [Derivation.commutator_apply, o.dt, apply_ite (b.d i), apply_ite (b.d j)]
    · rw [matrixSumIdentityEq, matrixSumIdentityEq, ← L.mulIdentity_3, ← L.subIdentity]; exact congrArg _ (funext (o.evalEqZero_7 i j))
  · obtain ⟨ε, hε⟩ := o.flipCondition
    have smImpl : ∀ (x : MatrixMvPolynomialCondition n A) j, ∑ r, g (ε j) (ε r) * x (ε r) = ∑ s, g (ε j) s * x s := fun x j =>
      Fintype.sum_of_injective (fun r => (ε r).1) (Subtype.val_injective.comp ε.injective) _ _ (fun s z => by
        rw [f _ s ((ε j).2.1.trans_lt (lt_of_le_of_ne (abs_le.1 (w s)).1 fun t =>
          z ⟨ε.symm ⟨s, t.symm, trivial⟩, by simp⟩)), zero_mul]) fun _ => rfl
    have : (of fun i j => (g *ᵥ (y i + b.A i)) (ε j).1) = (of fun i j => b.A i (ε j).1) * (of fun i j => g (ε i) (ε j))ᵀ :=
      Matrix.ext fun i j => (smImpl _ j).symm.trans (Finset.sum_congr rfl fun r _ => by
        have spanUniv_3 : ad H.L A (y i) ∈ submoduleInProof_7 H A (aIdentity μ) := by
          rw [← hy]
          exact submoduleIff_23.2 (blockTriangularIff.1 (mulEqSubmodule (insertDistinct f v) fun r s z => (congrArg (b.d i) (f r s z)).trans (map_zero _)))
        rw [Pi.add_apply, γ.toTwoFamGenSymData.valueEqZero_7 spanUniv_3 (i := ε r) fun z => absurd (le_of_le_of_eq z (ε r).2.1 : (0 : ℤ) ≤ -1) (by omega), zero_add]
        exact mul_comm _ _)
    refine ⟨ε, (congrArg (fun M => IsUnit (det M)) this).mpr ?_⟩
    rw [det_mul, det_transpose]
    refine hε.mul (isUnit_det_of_right_inverse (B := of fun i j => g⁻¹ (ε i) (ε j))
      (Matrix.ext fun i j => (smImpl (g⁻¹ · (ε j)) i).trans ((congrFun₂ (mul_nonsing_inv g v) _ _).trans ?_)))
    simp [one_apply, Subtype.val_inj]
  · show (g'.map (b.d i) + g' * ad H.L A (g *ᵥ (y i + b.A i))) * g = _ * g' * g
    rw [← xInProof_6 (E i), mul_assoc _ g' g, show g' * g = _ from e, xInProof_6 (o.flat i), ← mul_assoc]
    exact congrArg (· * b.G) (submoduleFrame b.φ (b.d i))

theorem derivationSubmoduleIdentity_4 (a : DerivationSubmoduleDiagonalCondition H (ChevalleyGroups.evalGt ⊤ μ) g) : derivationSubmodule p H μ A * g = g * derivationSubmodule p H μ A := Matrix.ext fun i j => by
  rw [derivationSubmodule, diagonal_mul, mul_diagonal, mul_comm]
  by_cases z : g i j = 0
  · rw [z, zero_mul, zero_mul]
  · rw [sub_eq_zero.1 ((sub_dotProduct _ _ _).symm.trans (subalgebraIff.1 (a.2 i j z)))]
theorem derivationSubmoduleDiagonal (a : DerivationSubmoduleDiagonalCondition H (ChevalleyGroups.evalGt ⊤ μ) g) : AddSubgroupMonoEqZeroOfNegEqZeroOf H μ g := blockTriangularIff.2 fun i j z => (subalgebraIff.1 (a.2 i j z)).ge
theorem derivationSubmodule_4 : AddSubgroupMonoEqZeroOfNegEqZeroOf H μ (derivationSubmodule p H μ A) := blockTriangularIff.2 (diagonalInProof_2 (zero_mem _) _)
theorem subalgebraEvalGt (w : ∀ i, |H.wt i ⬝ᵥ μ| ≤ 1) (P : IsRegularIsAdicCompleteCondition p A) (a : DerivationSubmoduleDiagonalCondition H (ChevalleyGroups.evalGt ⊤ μ) u) (a' : DerivationSubmoduleDiagonalCondition H (ChevalleyGroups.evalGt ⊤ μ) u') (f : AddSubgroupMonoEqZeroOfNegEqZeroOf H μ g)
    (e : CommuteIsHomogeneousCondition φ (derivationSubmodule p H μ A * u) (derivationSubmodule p H μ A * u') g) : submoduleAddSubmonoid H (ChevalleyGroups.evalGt ⊤ μ) g := by
  have e' : derivationSubmodule p H μ A * g = u'⁻¹ * (g.map φ * u) * derivationSubmodule p H μ A := by
    rw [mul_assoc, mul_assoc, ← derivationSubmoduleIdentity_4 a, ← e, derivationSubmoduleIdentity_4 a', mul_assoc, nonsing_inv_mul_cancel_left _ _ (analyticAtGtDet a')]
  have : ∀ N, g.map (mk (span {(p : A) ^ N})) ∈ submoduleInProof_7 H _ (ChevalleyGroups.evalGt ⊤ μ) := fun N => by
    induction N with
    | zero => exact fun _ _ _ => Ideal.Quotient.eq_zero_iff_mem.2 (by simp)
    | succ N ih =>
      have x : (u'⁻¹ * (g.map φ * u)).map (mk (span {(p : A) ^ N})) ∈ submoduleInProof_7 H _ (ChevalleyGroups.evalGt ⊤ μ) := by
        rw [Matrix.map_mul, Matrix.map_mul]
        refine ChevalleyGroups.mulMemSubmodule (submoduleIff_23.2 (aevalIdentity_7 (isAlgebraicValuation a') _).2) (ChevalleyGroups.mulMemSubmodule (S := ChevalleyGroups.evalGt ⊤ μ) (fun i j z => ?_) (submoduleIff_23.2 (aevalIdentity_7 a _).2)
          fun _ x _ => add_mem x) fun _ x _ => add_mem x
        exact Ideal.Quotient.eq_zero_iff_dvd _ _ |>.2 (by simpa using map_dvd φ ((Ideal.Quotient.eq_zero_iff_dvd _ _).1 (ih i j z)))
      refine fun i j z => (Ideal.Quotient.eq_zero_iff_dvd _ _).2 ?_
      rcases lt_or_gt_of_ne fun t : H.wt i ⬝ᵥ μ = H.wt j ⬝ᵥ μ => z (subalgebraIff.2 (by rw [sub_dotProduct, t, sub_self])) with t | t
      · rw [f i j t]; exact dvd_zero _
      obtain ⟨s, hs⟩ := (Ideal.Quotient.eq_zero_iff_dvd _ _).1 (x i j z)
      obtain ⟨r, hr⟩ : ∃ r, (1 - H.wt j ⬝ᵥ μ).toNat = (1 - H.wt i ⬝ᵥ μ).toNat + r + 1 :=
        Nat.exists_eq_add_of_lt (by have := (abs_le.1 (w i)).2; omega)
      have := congrFun₂ e' i j
      rw [derivationSubmodule, diagonal_mul, mul_diagonal, hs, hr] at this
      exact ⟨s * p ^ r, (P.1.pow _).left (this.trans (by ring))⟩
  exact submoduleIff_23.1 fun i j z => mvPowerSeriesDvdDiagonal P fun N => this N i j z
theorem mMembership (P : IsRegularIsAdicCompleteCondition p A) {M : Ideal A} (h : M.IsMaximal) : (p : A) ∈ M := Ideal.mem_sInf.1 (arithmeticEqMvPolynomial P) ⟨bot_le, h⟩
theorem idealMvPolynomial (hp : p.Prime) (hc : c < p) (κ : polynomialInProof_3 H c) (σ : B →+* B) (Q : IsRegularIsAdicCompleteCondition p B) (m : (idealValuationSubring p B).IsMaximal) (j : B →+* A) (P : IsRegularIsAdicCompleteCondition p A)
    (q : (idealValuationSubring p A).IsPrime) (a : DerivationSubmoduleDiagonalCondition H (ChevalleyGroups.evalGt ⊤ μ) g) (o : SubalgebraSubringCondition H g) {z : FlipCondition n ℤ} (e : affineHeightIdeal p (k + 1) g (z.map (Int.castRingHom A))) :
    ∃ g' ∈ EvalCondition_2 H μ σ, affineHeightIdeal p (k + 1) g (g'.map j) := by
  obtain ⟨P₀, s⟩ := eqLocusDvdX σ Q.1 Q.2
  have γ := (κ.existsIsUnitFactorial _ (isUnitFactorial_2 hp hc (arithmeticEqMvPolynomial P₀))).1
  let τ := j.comp (σ.eqLocus (.id B)).subtype
  have idealEqTop : (z.map (Int.castRingHom _)).map τ = z.map (Int.castRingHom A) := Matrix.ext fun _ _ => map_intCast τ _
  obtain ⟨x, b, e'⟩ := existsSpanIdeal (Λ := ChevalleyGroups.evalGt ⊤ μ) (k := k) (g := z.map (Int.castRingHom _)) γ P₀ ((submoduleSubfieldIff_2 (γ.map (mk _))).1 fun t => by
    have := (submoduleSubfieldIff_2 ((γ.map τ).map (mk _))).2 (spanIff_2.1 e ▸ aevalIdentity_7 a _) t
    rw [submoduleSubfieldIdentity_8, ← idealEqTop, submoduleSubfieldIdentity_8] at this
    rw [submoduleSubfieldIdentity_8]
    exact Matrix.ext fun r r' => (Ideal.Quotient.eq_zero_iff_dvd _ _).2 (s _ _ (powDvdA_4 (f := j) m q.ne_top P.1 _ _
      ((Ideal.Quotient.eq_zero_iff_dvd _ _).1 (congrFun₂ this r r')))))
  have e2 : affineHeightIdeal p (k + 1) g (x.map τ) := gInProof_2 e (idealEqTop ▸ spanIffG (sumIdentity_24 e' τ))
  have : IsLocalRing B := .of_unique_max_ideal ⟨_, m, fun M h =>
    (m.eq_of_le h.ne_top ((Ideal.span_singleton_le_iff_mem _).2 (mMembership Q h))).symm⟩
  have v := isUnitFactorial_2 hp hc (arithmeticEqMvPolynomial Q)
  obtain ⟨F, _, _, f, hf⟩ := polynomialEqEval _ q
  have b' := aevalIdentity_7 b (σ.eqLocus (.id B)).subtype
  refine ⟨_, ⟨subMembership (κ.existsIsUnitFactorial B v).1 (κ.existsIsUnitFactorial B v).2 (κ.loc B v _ b'.1 F (f.comp j) ?_) b', Matrix.ext fun r r' => (x r r').2⟩, e2⟩
  have := o.2 F f
  rwa [matrixSubEqZeroEq e2 ((map_natCast f p).symm.trans (hf.ge (Ideal.mem_span_singleton_self _)))] at this
theorem traceLeCard (hp : p.Prime) (hc : c < p) (κ : polynomialInProof_3 H c) (P : IsRegularIsAdicCompleteCondition p A) (a : IsUnitCondition H.L g) {ε : Fin m → A}
    (o : CompleteOrthogonalIdempotents ε) (q : ∀ i, (span {(p : A), 1 - ε i}).IsPrime) : ∃ η : A, η * η = η ∧
      ∀ (F : Type) [Field F] (f : A →+* F), (f η ≠ 0 → g.map f ∈ G H ⊤ ⊤) ∧ ((p : F) = 0 → g.map f ∈ G H ⊤ ⊤ → f η ≠ 0) := by
  classical
  have v := isUnitFactorial_2 hp hc (arithmeticEqMvPolynomial P)
  let s := Finset.univ.filter fun i => ∃ (F : Type) (_ : Field F) (f : A →+* F), (p : F) = 0 ∧ f (ε i) ≠ 0 ∧ g.map f ∈ G H ⊤ ⊤
  have t : ∀ {F : Type} [Field F] (f : A →+* F) {i}, f (ε i) ≠ 0 → f (1 - ε i) = 0 := fun f i z =>
    (mul_eq_zero.1 (by rw [← map_mul, (o.idem i).mul_one_sub_self, map_zero])).resolve_left z
  have t' : ∀ {F : Type} [Field F] (f : A →+* F) {i}, f p = 0 → f (1 - ε i) = 0 → span {(p : A), 1 - ε i} ≤ RingHom.ker f :=
    fun f i x y => Ideal.span_le.2 (Set.pair_subset x y)
  refine ⟨∑ i ∈ s, ε i, o.isIdempotentElem_sum, fun F _ f => ⟨fun z => ?_, fun z h e => ?_⟩⟩
  · obtain ⟨i, hi, z⟩ := Finset.exists_ne_zero_of_sum_ne_zero (map_sum f ε s ▸ z)
    obtain ⟨F₀, _, f₀, x1, x2Impl, powBoundInProof_2⟩ := (Finset.mem_filter.1 hi).2
    obtain ⟨M, hM, le⟩ := Ideal.exists_le_maximal _ (RingHom.ker_isPrime f).ne_top
    obtain ⟨F₁, _, _, f₁, rfl⟩ := polynomialEqEval M hM.isPrime
    exact κ.adjoinMembership_2 v a (RingHom.ker_isPrime f) le (fun _ => id)
      (κ.adjoinMembership_2 v a (q i) (t' f₀ ((map_natCast f₀ p).trans x1) (t f₀ x2Impl)) (t' f₁ (mMembership P hM) (le (t f z))) powBoundInProof_2)
  · obtain ⟨i, -, x⟩ := Finset.exists_ne_zero_of_sum_ne_zero (s := Finset.univ) (f := fun i => f (ε i))
      (by rw [← map_sum, o.complete, map_one]; exact one_ne_zero)
    exact x (by rw [← o.mul_sum_of_mem (s := s) (Finset.mem_filter.2 ⟨Finset.mem_univ i, F, _, f, z, x, h⟩), map_mul, e, mul_zero])

end PureShimura.PadicEtaleCharts.GMemOfEqOfMemTheory
