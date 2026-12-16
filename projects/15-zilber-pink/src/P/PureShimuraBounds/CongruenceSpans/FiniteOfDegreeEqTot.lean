import P.PureShimuraBounds.CongruenceSpans.WithReducibleMaxLtIff
import P.IntegralShimuraModels.MaximalSpecialFiniteness.TotSupportSingleSubset

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace PureShimura.AutomorphicModel.W
open MvPolynomial Set Function PureShimura.SubmoduleEqvCondition PureShimura.GradedRingModels Matrix
open SiegelModularVarieties (IdealIndRenameBindData)
open PureShimuraBounds (IsAlgebraicSubringCondition matrixInProof_9)
open PureShimuraBounds.M (submoduleAddSubmonoid)
section
variable {a : MvPolynomialTotalDegreeCondition_5} {T : subgroupInProof} (pt : ℂˣ × a.Y ≃ T.X) (g : a.G ≃* T.G)
structure FInProof (Γ : Subgroup a.G) {κ : Type} [Fintype κ] (θ : κ → a.H) (𝒯 : Finset (Finset κ)) {e : ℕ} (m : T.AlgebraicNumbersMatrixIntermediate)
    (ε : m.κ ≃ (Fin (e + 1) → κ)) (s : ℂ) : Prop where
  subMembership : ∀ γ, g γ ∈ m.Γ ↔ γ ∈ Γ
  ev : s ≠ 0 ∧ ∀ y i, T.ev (pt (1, y)) (m.z i) = (∏ l, a.ev y (θ (ε i l))) * s
  deg : m.e = Fintype.card κ + 1
  aevalIdentity_3 : ∀ c, c ∈ m.χ ↔ c.degree = m.e ∧ ∃ A ∈ 𝒯, ∀ l ∈ A, ∃ i ∈ c.support, ∃ j, ε i j = l
def CutOutInWeightEvenCondition : Prop := ∀ Γ w (κ : Type) [Fintype κ] (θ : κ → a.H) 𝒯 e R, a.FiniteDimensionalCardInjAckData Γ w θ 𝒯 → T.k = w * (e + 1) →
  (∀ m ε, FInProof pt g Γ θ 𝒯 (e := e) m ε 1 → ∃ c : AlgebraicNumbersImpl, c ≠ 0 ∧ ∀ I, submoduleAddSubmonoid m R (c • m.J I)) →
  ∃ m ε s, FInProof pt g Γ θ 𝒯 (e := e) m ε s ∧ (∀ I, submoduleAddSubmonoid m R (m.J I)) ∧ ∃ E : Finset AlgebraicNumbersImpl, (∀ c ∈ E, IsAlgebraicSubringCondition R c) ∧
    ∀ (σ : ℂ ≃+* ℂ) Λ ℛ, (∀ c ∈ E, σ c.1 = c.1) → a.intermediateFieldMatrix σ Λ ℛ → (∀ N, Λ N ≤ Γ) →
      (∀ y y', ℛ 1 y y' → IdealIndRenameBindData (fun i => σ (a.ev y (θ i))) fun i => a.ev y' (θ i)) → ∃ Φ, T.AlgebraicNumbersAlgebraMapCondition σ Φ ∧ (∀ i, Φ (m.z i) = m.z i) ∧
        ∀ N (A : Subgroup T.G), 0 < N → (∀ γ ∈ Λ N, g γ ∈ A) → ∀ y y' t t', ℛ N y y' →
          ∃ s : ℂˣ, T.SubgroupEquivSubmoduleCondition σ Φ A (pt (t, y)) (s • pt (t', y'))
end
theorem matrixHomogeneousComponent {κ : Type} {R : ℕ} {P : MvPolynomial κ AlgebraicNumbersImpl} (h : matrixInProof_9 R P) (j : ℕ) : matrixInProof_9 R (homogeneousComponent j P) :=
  ⟨(totalDegree_le_of_support_subset fun d m => mem_support_iff.2 fun z => mem_support_iff.1 m (by
    rw [coeff_homogeneousComponent, z, ite_self])).trans h.1, fun d => by
      rw [coeff_homogeneousComponent]; split_ifs; exacts [h.2 d, PureShimuraBounds.AckLeAckLtAckRightTheory.subringCard (PureShimuraBounds.AckLeAckLtAckRightTheory.oneLeR (h.2 0))]⟩
namespace S2Impl
variable {a : MvPolynomialTotalDegreeCondition_5} {k e : ℕ} {S : S2Impl a k} {κ : Type} [Fintype κ] {Z : κ → a.H} {V : κ → S.F} {Γ : Subgroup a.G} {χ : Finset (κ →₀ ℕ)}
theorem aevalIdentity_382 (r : ∀ i, S.MapMulMapPCondition (k * 1) (V i) (Z i)) (P : MvPolynomial κ AlgebraicNumbersImpl) (j : ℕ) :
    (aeval (fun i => (r i).optionEquivLeftEqZero) P).1.coeff j = aeval V (homogeneousComponent j P) := by
  induction P using MvPolynomial.induction_on' with
  | add p q u v => simp only [map_add, Subalgebra.coe_add, Polynomial.coeff_add, u, v]
  | monomial d c =>
    have h := isHomogeneous_monomial c (rfl : d.degree = _)
    rw [mvPolynomialEqMonomial_6 r h, Polynomial.coeff_monomial, homogeneousComponent_of_mem h]
    simp only [eq_comm (a := j), apply_ite (aeval V), map_zero]
theorem powIdentity_980 {I : Fin (a.n + 1) → κ} {Q : MvPolynomial κ AlgebraicNumbersImpl} (q : Q.IsHomogeneous (k * (a.n + 1) + 1))
    (h : V (I 0) ^ (k * (a.n + 1)) * S.vandermondeGtDet (fun b => V (I b.succ) / V (I 0)) ^ k = aeval V Q) (n : V (I 0) ≠ 0) (n' : aeval V Q ≠ 0)
    (π : S.F →+* S.F) (c : ∀ c ∈ Q.coeffs, π (algebraMap AlgebraicNumbersImpl _ c) = algebraMap AlgebraicNumbersImpl _ c) (r : ∀ i l, V l ≠ 0 → π (V i / V l) = V i / V l)
    (i : κ) : π (V i) * S.arithmeticEqMvPolynomial π ^ k = V i := by
  replace r := fun i => r i _ n
  have e : aeval V Q = aeval (fun i => V i / V (I 0)) Q * V (I 0) ^ (k * (a.n + 1) + 1) := by
    rw [← aevalIdentity_61 q]; simp only [div_mul_cancel₀ _ n]
  have p : π (aeval (fun i => V i / V (I 0)) Q) = aeval (fun i => V i / V (I 0)) Q := by
    rw [aeval_def, eval₂_eq, map_sum]
    exact Finset.sum_congr rfl fun d m => by
      rw [map_mul, c _ (coeff_mem_coeffs d (mem_support_iff.1 m))]; simp only [r, map_prod, map_pow]
  have d := S.ringHomMapDetEq π fun b => V (I b.succ) / V (I 0)
  simp only [r] at d
  rw [e] at h n'
  rw [pow_succ, mul_left_comm, mul_right_inj' (pow_ne_zero _ n)] at h
  have t := congrArg π h
  rw [map_mul, p, map_pow] at t
  rw [← div_mul_cancel₀ (V i) n, map_mul, r, mul_assoc]
  exact congrArg _ (mul_left_cancel₀ (left_ne_zero_of_mul n') (by rw [← mul_assoc, ← t, ← mul_pow, mul_comm (π _), ← d, h]))
variable (m : M1Impl Z V Γ e χ)
include m
theorem M1Impl.smul {b : AlgebraicNumbersImpl} (b0Impl : b ≠ 0) : M1Impl (fun i => Z i * algebraMap ℂ a.H b.1) (fun i => V i * algebraMap AlgebraicNumbersImpl S.F b) Γ e χ := by
  have n : b.1 ≠ 0 := fun z => b0Impl (Subtype.ext z)
  have v : ∀ y f, a.ev y (f * algebraMap ℂ a.H b.1) = a.ev y f * b.1 := fun y f => by rw [map_mul, AlgHom.commutes]; rfl
  refine ⟨fun i => (m.re i).mul (S.algebraMapAlgebraicNumbers_3 b), m.op, fun i γ g => by rw [map_mul, AlgEquiv.commutes, ← mul_assoc, m.isHomogeneousIdentity i γ g],
    fun j f u => ?_, m.free, m.psImpl, fun y => (m.wz y).imp fun I h => ⟨(v _ _).trans_ne (mul_ne_zero h.1 n), ?_⟩, m.hDegreeEqE,
    fun y => (m.p1 y).imp fun c h => ⟨h.1, fun i t => (v _ _).trans_ne (mul_ne_zero (h.2 i t) n)⟩, fun w c u => ?_⟩
  · obtain ⟨P, p, rfl⟩ := m.full j f u
    exact ⟨_, p.C_mul (b.1⁻¹ ^ j), by rw [aevalIdentity_61 (p.C_mul _), map_mul, aeval_C, mul_right_comm, ← map_pow, ← map_mul, ← mul_pow,
      inv_mul_cancel₀ n, one_pow, map_one, one_mul]⟩
  · rw [show a.pderivDivisibility ((fun i => Z i * algebraMap ℂ a.H b.1) ∘ I) = algebraMap ℂ a.H b.1 ^ _ * a.pderivDivisibility (Z ∘ I) from (congrArg det (Matrix.ext fun i => Fin.cases (mul_comm _ _)
      fun p => ((a.d p).leibniz _ _).trans (by rw [Derivation.map_algebraMap, smul_zero, zero_add]; rfl))).trans (det_smul _ _),
      map_mul, map_pow, AlgHom.commutes]
    exact mul_ne_zero (pow_ne_zero _ n) h.2
  obtain ⟨y, h⟩ := m.p2 w c fun j P p z => u j P p (by rw [aevalIdentity_61 p, z, zero_mul])
  exact ⟨((Units.mk0 _ n)⁻¹ * y.1, y.2), fun i => (h i).trans (by
    rw [v, pow_one, pow_one, mul_assoc]; exact congrArg _ ((Units.mk0 _ n).mul_inv_cancel_left _).symm)⟩
theorem M1Impl.logLeLogHeight {E : Finset AlgebraicNumbersImpl} (fx : ∀ π : S.F →+* S.F, (∀ c ∈ E, π (algebraMap AlgebraicNumbersImpl _ c) = algebraMap AlgebraicNumbersImpl _ c) →
    (∀ i l, V l ≠ 0 → π (V i / V l) = V i / V l) → ∀ i, π (V i) * S.arithmeticEqMvPolynomial π ^ k = V i) {σ : ℂ ≃+* ℂ} {Λ ℛ} (s : ∀ c ∈ E, σ c.1 = c.1)
    (r : a.intermediateFieldMatrix σ Λ ℛ) (l : ∀ N, Λ N ≤ Γ) (p : ∀ y y', ℛ 1 y y' → IdealIndRenameBindData (fun i => σ (a.ev y (Z i))) fun i => a.ev y' (Z i)) :
    ∃ Φ, S.T.AlgebraicNumbersAlgebraMapCondition σ Φ ∧ (∀ i, Φ (m.minpolyIdentity.z i) = m.minpolyIdentity.z i) ∧ ∀ N (A : Subgroup a.G), 0 < N → (∀ γ ∈ Λ N, γ ∈ A) → ∀ y y' : S.X,
      ℛ N y.2 y'.2 → ∃ s : ℂˣ, S.T.SubgroupEquivSubmoduleCondition σ Φ A y (s • y' : S.X) := by
  have key : ∀ (σ : ℂ ≃+* ℂ) ℛ, (∀ c ∈ E, σ c.1 = c.1) → a.intermediateFieldMatrix σ Λ ℛ → (∀ y y', ℛ 1 y y' →
      IdealIndRenameBindData (fun i => σ (a.ev y (Z i))) fun i => a.ev y' (Z i)) → ∃ π : S.F →+* S.F, (∀ x, subalgebraInProof_9 σ ℛ x (π x)) ∧
        ∀ i, π (V i) * S.arithmeticEqMvPolynomial π ^ k = V i := fun σ ℛ s r p =>
    (existsSubalgebra_3 r).imp fun π q => ⟨q, fx π (fun c h => (subalgebraEqY r (q _) (subalgebraInProof_145 c)).trans (congrArg _ (Subtype.ext (s c h)))) fun i j n =>
      have n := mt (m.re j).z.1 n
      have h := (m.re i).evalLePow (m.re j) n
      subalgebraEqY r (q _) ⟨1, one_pos, _, _, _, _, n, n, h, h, fun y y' z => (p y y' z).imp fun c z => ⟨z.1, congrFun z.2 i, congrFun z.2 j⟩⟩⟩
  obtain ⟨π, q, f⟩ := key σ ℛ s r p
  obtain ⟨π', q', f'⟩ := key σ.symm _ (fun c h => σ.symm_apply_eq.2 (s c h).symm) (flipGt r) fun y' y z =>
    (p y y' z).elim fun c z => ⟨σ.symm c⁻¹, by simp [z.1], _root_.funext fun i => tEqMul z.1 (congrFun z.2 i)⟩
  refine ⟨subgroupEquiv_2 (fun x => subalgebraEqY r (q _) (q' x).symm) (fun x => subalgebraEqY (flipGt r) (q' _) (q x).symm)
    (adjoinLeSubmodule r m q f) (adjoinLeSubmodule (flipGt r) m q' f'), S.isFractionRingRingEquivOfRingEquiv (fun _ => rfl) fun c => ⟨_, rfl, subalgebraEqY r (q _) (subalgebraInProof_145 c)⟩,
    fun i => Subtype.ext (monomialIdentityPowOneEq m f i), fun N A n h y y' z => ?_⟩
  obtain ⟨c, c0, d⟩ := p _ _ (((r.tot N n).2.2 _ _ z).2 1 (one_dvd N))
  have c1 := mul_ne_zero c0 y'.1.ne_zero
  exact ⟨.mk0 _ (div_ne_zero ((map_ne_zero σ).2 y.1.ne_zero) c1), fun g z' => valuationStrictBound r m q f (fun _ => rfl) n (l N)
    (y := y) (y' := _ • y') (c := c) z (congrFun d) ((mul_left_comm _ _ _).trans (div_mul_cancel₀ _ c1)) g fun γ o => z' γ (h γ o)⟩
omit m in
theorem canonicalHeights_31 (S : S2Impl a k) : CutOutInWeightEvenCondition (a := a) (T := S.T) (.refl _) (.refl _) := fun Γ w κ _ θ 𝒯 e R b hk H => by
  classical
  replace hk : k = w * (e + 1) := hk
  obtain ⟨v, u, -⟩ := S.powIdentity_2 b.toBsImpl
  obtain ⟨χ, hχ⟩ : ∃ χ : Finset ((Fin (e + 1) → κ) →₀ ℕ), ∀ c, c ∈ χ ↔
      c.degree = Fintype.card κ + 1 ∧ ∃ A ∈ 𝒯, ∀ l ∈ A, ∃ i ∈ c.support, ∃ j, i j = l :=
    ⟨_, fun _ => Finset.mem_filter.trans (and_congr_left' (Finsupp.finite_of_degree_eq _).mem_toFinset)⟩
  have m := matrixEqOne_4 b u hk hχ
  obtain ⟨c, c0, h⟩ := H m.minpolyIdentity (.refl _) ⟨fun _ => Iff.rfl, ⟨one_ne_zero, fun y i => (powIdentity_136 (m.re i) rfl (1, y)).trans
    (congrArg₂ (· * ·) (map_prod _ _ _) (one_pow 1))⟩, rfl, hχ⟩
  choose P p1 p2 using h
  have c1 := inv_ne_zero c0
  have c2 : c⁻¹.1 ≠ 0 := fun z => c1 (Subtype.ext z)
  have m' := m.smul c1
  have z : ∀ y (i : Fin (e + 1) → κ), a.ev y ((∏ l, θ (i l)) * algebraMap ℂ a.H c⁻¹.1) = (∏ l, a.ev y (θ (i l))) * c⁻¹.1 :=
    fun y i => by rw [map_mul, map_prod, AlgHom.commutes]; rfl
  have q := fun I => homogeneousComponent_isHomogeneous (k * (a.n + 1) + 1) (P I)
  replace p2 := fun I => ((Polynomial.coeff_smul _ _ _).trans (congrArg _ (Polynomial.coeff_monomial_same _ _))).symm.trans
    ((congrArg (fun f : S.R => f.1.coeff (k * (a.n + 1) + 1)) (p2 I)).trans (aevalIdentity_382 m.re (P I) _))
  have p3Impl : ∀ I : Fin (a.n + 1) → Fin (e + 1) → κ, ((∏ l, v (I 0 l)) * algebraMap AlgebraicNumbersImpl S.F c⁻¹) ^ (k * (a.n + 1)) * S.vandermondeGtDet (fun b =>
      (∏ l, v (I b.succ l)) * algebraMap AlgebraicNumbersImpl S.F c⁻¹ / ((∏ l, v (I 0 l)) * algebraMap AlgebraicNumbersImpl S.F c⁻¹)) ^ k =
      aeval (fun i : Fin (e + 1) → κ => (∏ l, v (i l)) * algebraMap AlgebraicNumbersImpl S.F c⁻¹) (homogeneousComponent (k * (a.n + 1) + 1) (P I)) :=
    fun I => ((aevalIdentity_61 (q I) _ _).trans ((congrArg (· * _) (p2 I).symm).trans (by
      have t : algebraMap AlgebraicNumbersImpl S.F c * algebraMap AlgebraicNumbersImpl S.F c⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel₀ c0, map_one]
      simp only [mul_div_mul_right _ _ (right_ne_zero_of_mul_eq_one t), Algebra.smul_def]
      rw [pow_succ', mul_mul_mul_comm, t, one_mul, mul_pow, mul_right_comm]))).symm
  obtain ⟨y⟩ := isUnitEqResidue a
  obtain ⟨I, n, n'⟩ := m'.wz y
  replace n := mt (fun z => (congrArg (a.ev y) z).trans (map_zero _)) n
  refine ⟨m'.minpolyIdentity, .refl _, c⁻¹.1, ⟨fun _ => Iff.rfl, ⟨c2, fun y i => (powIdentity_136 (m'.re i) rfl (1, y)).trans
    ((congrArg₂ (· * ·) (z y i) (one_pow 1)).trans (mul_one _))⟩, rfl, hχ⟩, fun I => ⟨_, matrixHomogeneousComponent (p1 I) _,
      Subtype.ext ((congrArg _ (p3Impl I)).trans (mvPolynomialEqMonomial_6 m'.re (q I)).symm)⟩, _, fun x t => ?_, fun σ Λ ℛ s r l p =>
    (m'.logLeLogHeight (powIdentity_980 (q I) (p3Impl I) (mt (m'.re _).z.2 n) ((p3Impl I).symm.trans_ne (mt (powGtSucc m'.re n).z.2 (pow_ne_zero _ fun z =>
      n' ((congrArg _ z).trans (map_zero _)))))) s r l fun y y' t => ?_).imp fun Φ f => ⟨f.1, f.2.1, fun N A o h y y' t t' =>
        f.2.2 N A o h (t, y) (t', y')⟩⟩
  · obtain ⟨d, -, rfl⟩ := mem_coeffs_iff.1 t
    exact (matrixHomogeneousComponent (p1 I) _).2 d
  obtain ⟨d, d0, t⟩ := p y y' t
  have c3Impl := (map_ne_zero σ).2 c2
  refine ⟨d ^ (e + 1) * c⁻¹.1 / σ c⁻¹.1, div_ne_zero (mul_ne_zero (pow_ne_zero _ d0) c2) c3Impl, _root_.funext fun i => ?_⟩
  simp only [z, Pi.smul_apply, smul_eq_mul, map_mul σ, map_prod σ, fun i => show a.ev y' (θ i) = d * σ (a.ev y (θ i)) from congrFun t i,
    Finset.prod_mul_distrib, Finset.prod_const, Finset.card_fin]
  rw [mul_comm _ (σ _), ← mul_assoc, div_mul_cancel₀ _ c3Impl, mul_right_comm]
end S2Impl
end PureShimura.AutomorphicModel.W
namespace PureShimura.AutomorphicModel.W
open PureShimura.GradedRingModels
theorem existsSubgroup_3 (a : MvPolynomialTotalDegreeCondition_5) (k : ℕ) (c : a.AtTopCondition_4 k) : ∃ T : subgroupInProof, T.k = k ∧ ∃ K : a.SubmoduleParSubalgebraMatrixBindData T, CutOutInWeightEvenCondition K.pt K.g := by
  classical
  obtain ⟨S⟩ := rightNeZeroOfMulTransNe c
  refine ⟨S.T, rfl, ⟨.refl _, .refl _, fun _ _ _ => rfl, fun γ y => ⟨S.detNeAlgebraMap γ y, Prod.ext (mul_div_cancel _ _).symm rfl, rfl⟩,
    fun _ => Iff.rfl, ⟨fun γ => S.isFractionRingRingEquivOfRingEquiv (fun _ => rfl) fun c => ⟨c, rfl, S2Impl.algebraMapIdentity_153 γ c⟩, rfl⟩,
    fun b => ⟨(S.r b).eval 1, fun y => (Polynomial.eval₂_at_one (a.ev y).toRingHom).symm⟩, fun A o i f m => ?_,
    fun Γ w κ _ θ 𝒯 e b hk => ?_⟩, S.canonicalHeights_31⟩
  · obtain ⟨l, c, x, h, q, rfl⟩ := S.finrankBound_21 o m
    exact ⟨l, c, fun t => (q t).1.optionEquivLeftEqZero, fun t => ⟨S2Impl.ringHomEqSupport.2 ⟨_, _, (q t).1, rfl⟩, fun γ g => Subtype.ext ((S.algebraicNumbersEqMonomial γ rfl).trans
      (congrArg _ ((q t).2 γ g)))⟩, fun y => (map_sum _ _ _).trans (Finset.sum_congr rfl fun t _ => (map_smul _ _ _).trans
        (congrArg _ ((S2Impl.powIdentity_136 (q t).1 rfl (1, y)).trans ((congrArg _ (one_pow i)).trans (mul_one _))).symm))⟩
  replace hk : k = w * (e + 1) := hk
  obtain ⟨v, u, E, fx⟩ := S.powIdentity_2 b.toBsImpl
  obtain ⟨χ, hχ⟩ : ∃ χ : Finset ((Fin (e + 1) → κ) →₀ ℕ), ∀ c, c ∈ χ ↔
      c.degree = Fintype.card κ + 1 ∧ ∃ A ∈ 𝒯, ∀ l ∈ A, ∃ i ∈ c.support, ∃ j, i j = l :=
    ⟨_, fun _ => Finset.mem_filter.trans (and_congr_left' (Finsupp.finite_of_degree_eq _).mem_toFinset)⟩
  have m := S2Impl.matrixEqOne_4 b u hk hχ
  refine ⟨m.minpolyIdentity, .refl _, fun _ => Iff.rfl, fun y i => (S2Impl.powIdentity_136 (m.re i) rfl (1, y)).trans ((congrArg _ (one_pow 1)).trans
    ((mul_one _).trans (map_prod _ _ _))), fun A _ => A.card_le_univ.trans (Nat.le_succ _), hχ, E, fun σ Λ ℛ s r l p => ?_⟩
  have key : ∀ (σ : ℂ ≃+* ℂ) ℛ, (∀ c ∈ E, σ c.1 = c.1) → a.intermediateFieldMatrix σ Λ ℛ → (∀ y y', ℛ 1 y y' →
      SiegelModularVarieties.IdealIndRenameBindData (fun i => σ (a.ev y (θ i))) fun i => a.ev y' (θ i)) → ∃ π : S.F →+* S.F, (∀ x, S2Impl.subalgebraInProof_9 σ ℛ x (π x)) ∧
        ∀ I : Fin (e + 1) → κ, π (∏ l, v (I l)) * S.arithmeticEqMvPolynomial π ^ k = ∏ l, v (I l) := fun σ ℛ s r p =>
    (S2Impl.existsSubalgebra_3 r).imp fun π q => ⟨q, fun I => Eq.trans (by
      rw [congrArg (S.arithmeticEqMvPolynomial π ^ ·) hk]; simp [Finset.prod_mul_distrib, pow_mul]) (Finset.prod_congr rfl fun t _ => fx π
      (fun c h => (S2Impl.subalgebraEqY r (q _) (S2Impl.subalgebraInProof_145 c)).trans (congrArg _ (Subtype.ext (s c h)))) (fun i j x n h => S2Impl.subalgebraEqY r (q x)
        ⟨1, one_pos, _, _, _, _, n, n, h, h, fun y y' z => (p y y' z).imp fun c z =>
          ⟨z.1, congrFun z.2 i, congrFun z.2 j⟩⟩) (I t))⟩
  obtain ⟨π, q, f⟩ := key σ ℛ s r p
  obtain ⟨π', q', f'⟩ := key σ.symm _ (fun c h => σ.symm_apply_eq.2 (s c h).symm) (S2Impl.flipGt r) fun y' y z =>
    (p y y' z).elim fun c z => ⟨σ.symm c⁻¹, by simp [z.1], funext fun i => S2Impl.tEqMul z.1 (congrFun z.2 i)⟩
  refine ⟨S2Impl.subgroupEquiv_2 (fun x => S2Impl.subalgebraEqY r (q _) (q' x).symm) (fun x => S2Impl.subalgebraEqY (S2Impl.flipGt r) (q' _) (q x).symm)
    (S2Impl.adjoinLeSubmodule r m q f) (S2Impl.adjoinLeSubmodule (S2Impl.flipGt r) m q' f'), S.isFractionRingRingEquivOfRingEquiv (fun _ => rfl) fun c => ⟨_, rfl, S2Impl.subalgebraEqY r (q _) (S2Impl.subalgebraInProof_145 c)⟩,
    fun i => Subtype.ext (S2Impl.monomialIdentityPowOneEq m f i), fun N A n h y y' t t' z => ?_⟩
  obtain ⟨c, c0, d⟩ := p y y' (((r.tot N n).2.2 y y' z).2 1 (one_dvd N))
  have c1 := mul_ne_zero (pow_ne_zero (e + 1) c0) t'.ne_zero
  refine ⟨.mk0 _ (div_ne_zero ((map_ne_zero σ).2 t.ne_zero) c1), fun g z' => S2Impl.valuationStrictBound r m q f (fun _ => rfl) n (l N)
    (y := (t, y)) (c := c ^ (e + 1)) z (fun I => ?_) ((mul_left_comm _ _ _).trans (div_mul_cancel₀ _ c1)) g
    fun γ o => z' γ (h γ o)⟩
  show a.ev y' _ = _ * σ (a.ev y _)
  simp [fun i => show a.ev y' (θ i) = c * σ (a.ev y (θ i)) from congrFun d i, Finset.prod_mul_distrib]

end PureShimura.AutomorphicModel.W
