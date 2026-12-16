import P.IntegralShimuraModels.AutomorphicGradedModel.DomSubgroup
import P.PadicFrobeniusMethod.LocalFrobeniusData.ContainsSpecialLinearIntermediate3
import P.IntegralShimuraModels.EtaleCompletions.AlgebraicNumbers2
import P.IntegralShimuraModels.IntegralExpansions.ComapSubmodule

set_option autoImplicit false
noncomputable section
namespace PureShimura.IntegralAffineCharts.aLeCard
open PureShimura.GradedRingModels PureShimura.GradedRingModels.subgroupInProof PureShimura.GradedRingModels.subgroupInProof.AlgebraicNumbersMatrixIntermediate MvPolynomial PureShimura.distLeAdd.T
variable {T : subgroupInProof} {m : T.AlgebraicNumbersMatrixIntermediate} {V : ValuationSubring ℂ} {A : Subgroup T.G} {ι : Type} {F : T.X → ℂ} {j p : ℕ}

theorem submoduleMemSubring {P : MvPolynomial ι ℂ} (h : P.IsHomogeneous j) (c : ℂ) (x : ι → ℂ) : eval (fun i => c * x i) P = c ^ j * eval x P := by
  simp only [eval_eq, Finset.mul_sum, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
  exact Finset.sum_congr rfl fun d k => by rw [← h.degree_eq_sum_deg_support k]; ring
theorem aevalIdentity_125 {R : Type} [CommRing R] [Algebra R ℂ] (y : ι → T.X → ℂ) (P : MvPolynomial ι R) (x : T.X) :
    aeval y P x = aeval (y · x) P := comp_aeval_apply _ (Pi.evalAlgHom R (fun _ => ℂ) x) P
def MulNeZeroMapMulCondition (y : ι → T.R) (u : T.R) (F : T.X → ℂ) : Prop := ∀ x₀, T.ev x₀ u ≠ 0 → ∃ P Q : MvPolynomial ι ℂ,
  aeval (fun i => T.ev x₀ (y i)) Q ≠ 0 ∧ ∀ x, T.ev x u ≠ 0 → F x * aeval (fun i => T.ev x (y i)) Q = aeval (fun i => T.ev x (y i)) P
theorem linearIndependentIdentity [Finite ι] (o : A ∈ T.Op) (le : A ≤ m.Γ) {y : ι → T.R} (fx : ∀ i, y i ∈ T.aevalEqU A) {k₀ : m.κ} (h : MulNeZeroMapMulCondition y (m.z k₀) F) {c}
    (k : c ∈ m.χ) : ∃ (n l : ℕ) (a : Fin l → ℂ) (f : Fin l → T.R), (∀ i, f i ∈ T.aevalEqU A) ∧
      ∀ x, T.ev x ((m.optionEquivLeftEqZero c * m.z k₀) ^ n) * F x = ∑ i, a i * T.ev x (f i) := by
  let Y : ι ⊕ m.κ → T.R := Sum.elim y m.z
  have submoduleZMod_11 : ∀ i, Y i ∈ subgroupRingAut A := by rintro (i | i); exacts [fx i, fun g a => m.fMembership_2 i g (le a)]
  let ε : MvPolynomial _ ℂ →ₐ[ℂ] (T.X → ℂ) := aeval fun i x => T.ev x (Y i)
  let 𝔞 : Ideal (MvPolynomial (ι ⊕ m.κ) ℂ) := ⟨⟨⟨{Q | ∃ P, ε Q * F = ε P}, fun ⟨a, u⟩ ⟨b, v⟩ => ⟨a + b, by
    rw [map_add, add_mul, u, v, map_add]⟩⟩, 0, by simp⟩, fun P Q ⟨a, u⟩ => ⟨P * a, by rw [smul_eq_mul, map_mul, mul_assoc, u, map_mul]⟩⟩
  obtain ⟨n, P, e⟩ : (c.prod fun i j => X (.inr i) ^ j) * X (.inr k₀) ∈ 𝔞.radical := by
    rw [← vanishingIdeal_zeroLocus_eq_radical (K := ℂ)]
    refine fun ξ z => by_contra fun n => ?_
    simp only [map_mul, Finsupp.prod, map_prod, map_pow, aeval_X, mul_eq_zero, not_or, Finset.prod_eq_zero_iff, not_exists, not_and] at n
    obtain ⟨x, e⟩ := m.polynomialEqEval (aeval Y) (aeval ξ) o (fun s => (Algebra.adjoin_le (S := subgroupRingAut A) (Set.range_subset_iff.2 submoduleZMod_11))
      ((Algebra.adjoin_range_eq_range_aeval AlgebraicNumbersImpl _).ge ⟨s, rfl⟩)) (fun s q => (aeval_map_algebraMap ℂ ξ s).symm.trans (z _ ⟨0, by
        rw [show ε (map (algebraMap AlgebraicNumbersImpl ℂ) s) = 0 from _root_.funext fun x => by
          rw [aevalIdentity_125, aeval_map_algebraMap, ← comp_aeval_apply, q, map_zero]; rfl, zero_mul, map_zero]⟩))
      (fun i => X (.inr i)) (fun i => aeval_X _ _) ⟨c, k, fun i a q => n.1 i a (by
        rw [aeval_X] at q; rw [q, zero_pow (Finsupp.mem_support_iff.1 a)])⟩
    obtain rfl : ξ = fun i => T.ev x (Y i) := _root_.funext fun i => by simpa using e (X i)
    obtain ⟨P, Q, a, b⟩ := h x n.2
    refine mul_ne_zero n.2 a (Eq.trans ?_ (z (X (.inr k₀) * rename .inl Q) ⟨X (.inr k₀) * rename .inl P, ?_⟩))
    · rw [map_mul, aeval_X, aeval_rename]; rfl
    · ext x
      simp only [ε, Pi.mul_apply, aevalIdentity_125, map_mul, aeval_X, aeval_rename]
      by_cases q : T.ev x (m.z k₀) = 0
      · simp [Y, q]
      · exact (mul_assoc _ _ _).trans (congrArg _ ((mul_comm _ _).trans (b x q)))
  refine ⟨n, _, fun i => P.coeff (P.support.equivFin.symm i), fun i => ∏ l ∈ (P.support.equivFin.symm i).1.support,
    Y l ^ (P.support.equivFin.symm i).1 l, fun i => prod_mem (S := subgroupRingAut A) fun l _ => pow_mem (submoduleZMod_11 l) _, fun x => ?_⟩
  rw [P.support.equivFin.symm.sum_comp fun d => P.coeff d * T.ev x (∏ l ∈ d.1.support, Y l ^ d.1 l),
    Finset.sum_coe_sort _ fun d => P.coeff d * T.ev x (∏ l ∈ d.support, Y l ^ d l)]
  have := (congrFun e x).trans ((aevalIdentity_125 _ P x).trans ((aeval_def _ _).trans (eval₂_eq _ _ _)))
  simpa [ε, Y, AlgebraicNumbersMatrixIntermediate.optionEquivLeftEqZero, Finsupp.prod] using this
theorem gamIdentity_29 [Fintype ι] {a : ι → ℂ} {b : ι → T.R} (h : MvPolynomialIsHomogeneousCondition j F) (e : ∀ x, F x = ∑ i, a i * T.ev x (b i)) (x : T.X) :
    F x = ∑ i, a i * T.ev x ((T.gam (b i)).coeff j) := by
  have := Polynomial.eq_of_infinite_eval_eq (.monomial j (F x)) (∑ i, .C (a i) * (T.gam (b i)).map (T.ev x : T.R →+* ℂ))
    ((Set.finite_singleton 0).infinite_compl.mono fun s (z : s ≠ 0) => by
      have := (h (.mk0 s z) x).symm.trans (e _)
      simp only [← gamIdentity_3, Units.val_mk0] at this
      simpa [Polynomial.eval_finset_sum, Polynomial.eval_map, mul_comm] using this)
  simpa using congrArg (·.coeff j) this
def Dv (S : Subring T.R) (Z : T.R) : Submonoid T.R where
  carrier := {q | ∃ n : ℕ, ∃ r ∈ S, Z ^ n = q * r}
  one_mem' := ⟨0, 1, one_mem _, by simp⟩
  mul_mem' := fun ⟨n, r, a, u⟩ ⟨n', r', b, v⟩ => ⟨n + n', _, mul_mem a b, by rw [pow_add, u, v]; ring⟩
theorem centerInvariant [Finite ι] (etaleLamSubringIdentity : AutomorphicModel.ValuationRationalPointCondition) (valuationLtOne : IntegralExpansions.TwoFamGenSymData m V p) (o : A ∈ T.Op) (le : A ≤ m.Γ) (etaleLam : m.Et V A) {y : ι → T.R}
    (fx : ∀ i, y i ∈ T.aevalEqU A) {k₀ : m.κ} (h : MulNeZeroMapMulCondition y (m.z k₀) F) (hm : MvPolynomialIsHomogeneousCondition 0 F) (pt : ∃ x, m.Pt V x ∧ V.valuation (T.ev x (m.z k₀)) = 1)
    (valuationLePow : ∀ x, m.Pt V x → V.valuation (T.ev x (m.z k₀)) = 1 → F x ∈ V) {c} (k : c ∈ m.χ) {Z : T.R} (derivationInProof_3 : T.matrixInProof_16 j Z)
    (d₀ : m.z k₀ ∈ Dv (m.A V ⊤) Z) (d₁ : m.optionEquivLeftEqZero c ∈ Dv (m.A V ⊤) Z) : ∃ (n r : ℕ) (a : Fin r → V) (b : Fin r → T.R),
      (∀ i, b i ∈ m.B V A ∧ T.matrixInProof_16 (j * n) (b i)) ∧ ∀ x, T.ev x Z ^ n * F x = ∑ i, (a i).1 * T.ev x (b i) := by
  obtain ⟨n, r, c', f, fx, e⟩ := linearIndependentIdentity o le fx h k
  obtain ⟨N, r, c', f, e'⟩ := etaleLamSubringIdentity T m V p valuationLtOne A o le etaleLam _ (m.lamMembership V k₀) pt r c' f fx
    (fun x i _ z => e x ▸ mul_mem (m.vMembership i.1 _ (pow_mem (mul_mem (m.aevalMemDegree V (K := ⊤) c) (m.lamMembership V k₀)) n)) (valuationLePow x i z)) c k
  obtain ⟨n', s, q, u⟩ := mul_mem (pow_mem d₁ N) (pow_mem (mul_mem d₁ d₀) n)
  exact ⟨n', r, c', fun i => (T.gam (s * f i)).coeff (j * n'), fun i => ⟨gamMembership (mul_mem (m.topBound le q) (f i).2) _, matrixGam _ _⟩,
    gamIdentity_29 (F := fun x => T.ev x Z ^ n' * F x) (fun t x => by simp only [derivationInProof_3 t x, hm t x]; ring) fun x => by
      simp only [map_mul, mul_left_comm _ (T.ev x s)]
      rw [← Finset.mul_sum, ← e', ← e, ← map_pow, u, map_mul, map_mul, map_pow]; ring⟩

theorem valuationEqOne_72 (hp : p.Prime) (lt : V.valuation p < 1) {N : ℕ} (n : ¬ p ∣ N) : V.valuation N = 1 :=
  (valuationIffCoeff V (natCast_mem V N)).2 fun z => by
    obtain ⟨P, i, k⟩ := valuationLtOne_4 (Int.castRingHom ℂ) V fun a => by simp
    obtain ⟨a, b, s⟩ := Nat.isCoprime_iff_coprime.2 (hp.coprime_iff_not_dvd.2 n)
    exact i.ne_top (P.eq_top_iff_one.2 (s ▸ add_mem (P.mul_mem_left _ ((k _).2 (by simpa))) (P.mul_mem_left _ ((k _).2 (by simpa)))))
theorem isAlgebraicAlgebraicNumbersMem [Finite ι] (a : ι → AlgebraicNumbersImpl) : PrimeValuationSubringCondition fun _ V => ∀ i, (a i).1 ∈ V := by
  have : Algebra.IsAlgebraic ℤ AlgebraicNumbersImpl := (IsFractionRing.comap_isAlgebraic_iff (K := ℚ)).2 inferInstance
  obtain ⟨d, d0, h⟩ := Algebra.IsAlgebraic.exists_integral_multiples ℤ (Set.finite_range a).toFinset
  refine ⟨d.natAbs, Int.natAbs_pos.2 d0, fun p hp n V l i => ?_⟩
  obtain ⟨w, e⟩ := IsIntegrallyClosed.isIntegral_iff.1 ((((h (a i) (by simp)).smul d.sign).map
    AlgebraicNumbersImpl.val.toRingHom.toIntAlgHom).tower_top (A := V))
  have := (V.valuation_le_one_iff _).2 w.2
  rwa [show (w : ℂ) = d.natAbs * (a i).1 from e.trans (by rw [smul_smul, Int.sign_mul_self_eq_natAbs]; simp), map_mul, valuationEqOne_72 hp l n, one_mul,
    V.valuation_le_one_iff] at this
def mvPolynomialInProof_6 (m : T.AlgebraicNumbersMatrixIntermediate) (V : ValuationSubring ℂ) : Prop := ∀ k, m.z k ≠ 0 → ∃ x, m.Pt V x ∧ V.valuation (T.ev x (m.z k)) = 1
theorem rationalPointEqOne (m : T.AlgebraicNumbersMatrixIntermediate) (x₀ : T.X) : PrimeValuationSubringCondition fun _ V => mvPolynomialInProof_6 m V := by
  have : IsAlgClosed AlgebraicNumbersImpl := IsAlgClosure.isAlgClosed ℚ
  obtain ⟨c, hc, n⟩ := ((m.pts _).1 ⟨x₀, rfl⟩).1
  have : ∀ k, ∃ w : m.κ → AlgebraicNumbersImpl, m.z k ≠ 0 → (∀ i, i = k ∨ i ∈ c.support → w i ≠ 0) ∧ ∃ x, (fun i => (w i).1) = fun i => T.ev x (m.z i) :=
    fun k => by
      by_cases z : m.z k = 0
      · exact ⟨0, fun a => (a z).elim⟩
      have : X k * ∏ i ∈ c.support, X i ∉ (RingHom.ker (aeval (R := AlgebraicNumbersImpl) m.z)).radical := by
        rw [(RingHom.ker_isPrime _).radical, RingHom.mem_ker, map_mul, map_prod]
        exact mul_ne_zero (by simpa) (Finset.prod_ne_zero_iff.2 fun i a q => n i a (by rw [aeval_X] at q; rw [q, map_zero]))
      rw [← vanishingIdeal_zeroLocus_eq_radical (K := AlgebraicNumbersImpl), mem_vanishingIdeal_iff] at this
      push Not at this
      obtain ⟨w, a, b⟩ := this
      simp only [map_mul, map_prod, aeval_X, mul_ne_zero_iff, Finset.prod_ne_zero_iff] at b
      exact ⟨w, fun _ => ⟨fun i q => q.elim (· ▸ b.1) (b.2 i), (m.pts _).2 ⟨⟨c, hc, fun i q => by simpa using b.2 i q⟩, fun P q =>
        (comp_aeval_apply w (Algebra.ofId AlgebraicNumbersImpl ℂ) P).symm.trans (by rw [a P q, map_zero])⟩⟩⟩
  choose w h using this
  obtain ⟨N, n0, a⟩ := isAlgebraicAlgebraicNumbersMem (Sum.elim w.uncurry fun i => (w.uncurry i)⁻¹)
  refine ⟨N, n0, fun p hp n V l k z => ?_⟩
  obtain ⟨b, x, e⟩ := h k z
  have u : ∀ i, i = k ∨ i ∈ c.support → V.valuation (T.ev x (m.z i)) = 1 := fun i q => congrFun e i ▸
    (valuationIffCoeff V (a p hp n V l (.inl (k, i)))).2 fun r => ((maximalIdealIff V).1 r).elim (fun s => b i q (by simpa using s)) fun s =>
      s (by simpa using a p hp n V l (.inr (k, i)))
  exact ⟨x, ⟨fun i => congrFun e i ▸ a p hp n V l (.inl (k, i)), c, hc, by
    simp only [AlgebraicNumbersMatrixIntermediate.optionEquivLeftEqZero, Finsupp.prod, map_prod, map_pow]
    exact Finset.prod_eq_one fun i q => by rw [u i (.inr q), one_pow]⟩, u k (.inl rfl)⟩
theorem existsMatrix_21 (normedFieldEqNorm : IntegralExpansions.cardOnePoint) (valuationLtOne : IntegralExpansions.TwoFamGenSymData m V p) {f : T.R} (a : f ∈ m.B V A) (h : ∀ w, m.valuationInProof V w → w.valuation (T.ι f) < 1) :
    ∃ n : ℕ, ∃ g ∈ m.B V A, p * g = f ^ n ∧ ∀ j, T.matrixInProof_16 j f → T.matrixInProof_16 (j * n) g := by
  have k := (normedFieldEqNorm T m V p valuationLtOne).2.1
  obtain ⟨n, e⟩ := (k f).2.2 (m.valuationBound_12.1 a).2
  have q : p * (algebraMap AlgebraicNumbersImpl T.R (p : AlgebraicNumbersImpl)⁻¹ * f ^ n) = f ^ n := by
    rw [← mul_assoc, ← map_natCast (algebraMap AlgebraicNumbersImpl T.R), ← map_mul, mul_inv_cancel₀ (Nat.cast_ne_zero.2 valuationLtOne.1.ne_zero), map_one, one_mul]
  refine ⟨n, _, m.valuationBound_12.2 ⟨mul_mem (s := subgroupRingAut A) ((subgroupRingAut A).algebraMap_mem _) (pow_mem (m.valuationBound_12.1 a).1 n), (k _).2.1 fun w u => ?_⟩, q,
    fun j d => by simpa using totalDegreeLeC (matrixAlgebraMap _) (diagonalIdentity d n)⟩
  have := e w u (h w u)
  rw [← map_pow, ← map_pow, ← q, map_mul, map_mul, map_natCast] at this
  exact (w.valuation_le_one_iff _).1 (le_of_mul_le_mul_left (this.trans_eq (mul_one _).symm) (by simp [zero_lt_iff, valuationLtOne.1.ne_zero]))

theorem valuationLtOne_31 (hp : p.Prime) (lt : V.valuation p < 1) {a : ℂ} (h : a ∈ V) (k : V.valuation (a ^ p - a) < 1) :
    ∃ z : ℤ, V.valuation (a - z) < 1 := by
  have := Fact.mk hp
  have r : ∀ b : V, V.valuation b < 1 ↔ IsLocalRing.residue V b = 0 := fun b => by
    rw [IsLocalRing.residue_eq_zero_iff, V.valuation_lt_one_iff]
  have : CharP (IsLocalRing.ResidueField V) p := (CharP.charP_iff_prime_eq_zero hp).2 (by simpa using (r p).1 lt)
  obtain ⟨z, e⟩ := (mem_bot_iff_intCast p _).1 ((Subfield.mem_bot_iff_pow_eq_self _ p (x := IsLocalRing.residue V ⟨a, h⟩)).2
    (by rw [← map_pow, ← sub_eq_zero, ← map_sub]; exact (r _).1 k))
  exact ⟨z, (r (⟨a, h⟩ - z)).2 (by rw [map_sub, map_intCast, e, sub_self])⟩
theorem aIdentity_53 {K : IntermediateField ℚ ℂ} [FiniteDimensional ℚ K] {σ : ℂ ≃+* ℂ} (p0 : p ≠ 0) (c : subgroupEquiv_3 p V)
    (h : ∀ a ∈ K, a ∈ V → ∃ z : ℤ, (a - z) / p ∈ V) (i : subalgebraInProof V σ) : ∀ a ∈ K, σ a = a := by
  have k : ∀ n : ℕ, ∀ a ∈ K, a ∈ V → ∃ w ∈ V, σ a - a = p ^ n * w := fun n => by
    induction n with
    | zero => exact fun a u v => ⟨_, (V.valuation_le_one_iff _).1 (i a v
        ((Algebra.IsAlgebraic.isAlgebraic (⟨a, u⟩ : K)).algHom K.val)).le, by simp⟩
    | succ n r =>
      intro a u v
      obtain ⟨z, e⟩ := h a u v
      obtain ⟨w, b, q⟩ := r _ (div_mem (sub_mem u (intCast_mem K z)) (natCast_mem K p)) e
      refine ⟨w, b, ?_⟩
      rw [pow_succ', mul_assoc, ← q, map_div₀, map_sub, map_natCast, map_intCast]; field_simp; ring
  have k : ∀ a ∈ K, a ∈ V → σ a = a := fun a u v => by
    obtain ⟨w, b, q⟩ := k 0 a u v
    have : (⟨w, b⟩ : V) = 0 := c.toIsHausdorff.haus _ fun n => by
      obtain ⟨w', b', q'⟩ := k n a u v
      rw [SModEq.zero, Ideal.span_singleton_pow, smul_eq_mul, Ideal.mul_top, Ideal.mem_span_singleton]
      exact ⟨⟨w', b'⟩, Subtype.ext (by simpa using q.symm.trans q')⟩
    simpa [show w = 0 from congrArg Subtype.val this, sub_eq_zero] using q
  exact fun a u => (V.mem_or_inv_mem a).elim (k a u) fun v => inv_injective ((map_inv₀ σ a).symm.trans (k _ (inv_mem u) v))
theorem finrankBound {v : matrixInProof_3.valuationSubringInProof p} (h : matrixInProof_3.ContainsSpecialLinearIntermediate_2 v) (b : ℂ) : ∃ c : AlgebraicNumbersImpl, v.V.valuation (b - c) < 1 := by
  obtain ⟨u, ⟨_, J, hJImpl⟩, e⟩ := h
  obtain ⟨y, c⟩ := (UniformSpace.Completion.denseRange_coe (α := PadicAlgCl p)).exists_dist_lt (J b) one_pos
  have i := Algebra.IsIntegral.isIntegral (R := ℚ_[p]) y
  obtain ⟨P, hP⟩ : ∃ P, P = minpoly ℚ_[p] y := ⟨_, rfl⟩
  obtain ⟨a, q⟩ := (DenseRange.piMap fun _ : Fin P.natDegree => Padic.denseRange_ratCast p).exists_mem_open
    (isOpen_lt (f := fun a => ‖y ^ P.natDegree + ∑ l, a l • y ^ l.1‖) (by fun_prop) (continuous_const (y := (1 : ℝ))))
    ⟨fun l => P.coeff l, by
      have := minpoly.aeval ℚ_[p] y
      rw [← hP, Polynomial.aeval_eq_sum_range, Finset.sum_range_succ, (hP ▸ minpoly.monic i : P.Monic).coeff_natDegree, one_smul,
        add_comm, Finset.sum_range] at this
      simp [this]⟩
  let Q : Polynomial ℚ := .X ^ P.natDegree + ∑ l, .C (a l) * .X ^ l.1
  have finsuppAntidiagIffDegree : Q.Monic := Polynomial.monic_X_pow_add (Polynomial.degree_sum_fin_lt _)
  have : ‖((Q.aroots (PadicAlgCl p)).map (y - ·)).prod‖ < 1 := by
    rw [← (IsAlgClosed.splits _).eval_eq_prod_roots_of_monic (finsuppAntidiagIffDegree.map _), Polynomial.eval_map_algebraMap]
    simpa [Q, Algebra.smul_def] using q
  obtain ⟨r, hr, k⟩ : ∃ r ∈ Q.aroots (PadicAlgCl p), ‖y - r‖ < 1 := by_contra fun n => this.not_ge (Multiset.prod_induction (1 ≤ ‖·‖) _
    (fun a b s t => by rw [norm_mul]; exact one_le_mul_of_one_le_of_one_le s t) norm_one.ge fun a s => by
      obtain ⟨r, s', rfl⟩ := Multiset.mem_map.1 s
      exact le_of_not_gt fun t => n ⟨r, s', t⟩)
  let g : PadicAlgCl p →+* ℂ := J.symm.toRingHom.comp (algebraMap _ ℂ_[p])
  refine ⟨⟨g r, mem_algebraicClosure_iff.2 (IsAlgebraic.algHom g.toRatAlgHom ⟨Q, finsuppAntidiagIffDegree.ne_zero, (Polynomial.mem_aroots.1 hr).2⟩)⟩,
    (maximalIdealIff _).2 ((eq_or_ne _ _).imp_right fun n z => ?_)⟩
  have : ‖J (b - g r)‖ < 1 := by
    rw [map_sub, show J (g r) = r from J.apply_symm_apply _, ← sub_add_sub_cancel _ (y : ℂ_[p])]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt (dist_eq_norm (J b) _ ▸ c) (by
      rwa [← PadicComplex.norm_extends, UniformSpace.Completion.coe_sub] at k))
  rw [e, hJImpl, map_inv₀, norm_inv] at z
  exact z.not_gt ((one_lt_inv₀ (norm_pos_iff.2 ((map_ne_zero J).2 n))).2 this)

end PureShimura.IntegralAffineCharts.aLeCard
