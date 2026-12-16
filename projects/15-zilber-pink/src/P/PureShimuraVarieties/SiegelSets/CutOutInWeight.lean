import P.PureShimuraVarieties.SiegelSets.LieEventuallyAll
import P.PureShimuraVarieties.SiegelSets.MvPolynomial
import P.SiegelModularVarieties.PureShimuraAssembly.SpanBoundLeK
import P.MixedShimuraVarieties.MixedCaseAssembly.C0Deriv
import P.PureShimuraVarieties.HermitianSymmetricDomains.StatementEqProofType2

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds.AppendBijTheory.ExistsNormLeOneLeDivTheory
open Matrix MvPolynomial PureShimura PolydiscPointCounting Filter
open AutomorphicForms (cardEqT)

section
variable {κ : Type} {r r' : ℕ}
theorem totalDegreeLeCoeff (P : MvPolynomial κ ℤ) : ∀ᶠ b : ℕ in atTop, TotalDegreeCondition b P := by
  filter_upwards [eventually_ge_atTop P.totalDegree, (eventually_all_finset P.support).2 fun m _ => nz |P.coeff m|] with b l h
  refine ⟨l, fun m => by_cases (h m) fun k => ?_⟩
  rw [notMem_support_iff.1 k, abs_zero]
  exact b.cast_nonneg
theorem atTopInProof_34 {s : ℕ} {ζ : V s} {Q : MvPolynomial κ ℂ} (h : ∀ m ∈ Q.support, Q.coeff m ∈ Set.range ζ) : ∀ᶠ b in atTop, MvPolynomialAevalCondition_8 ζ b Q := by
  obtain ⟨P, e⟩ : Q ∈ (aeval (Sum.elim (fun i => C (ζ i)) X) : MvPolynomial (Fin s ⊕ κ) ℤ →ₐ[ℤ] MvPolynomial κ ℂ).range := by
    rw [Q.as_sum]
    refine sum_mem fun m k => ?_
    obtain ⟨i, e⟩ := h m k
    rw [monomial_eq, ← e, Finsupp.prod]
    exact mul_mem ((AlgHom.mem_range _).2 ⟨X (.inl i), aeval_X _ _⟩)
      (Subalgebra.prod_mem _ fun j _ => Subalgebra.pow_mem _ ((AlgHom.mem_range _).2 ⟨X (Sum.inr j), aeval_X _ _⟩) _)
  exact (totalDegreeLeCoeff P).mono fun b u => ⟨P, u, e.symm⟩
theorem existsRangeAtTop {𝒬 : Set (MvPolynomial κ ℂ)} (f : 𝒬.Finite) : ∃ Z : Set ℂ, Z.Finite ∧
    ∀ s (ζ : V s), Z ⊆ Set.range ζ → ∀ᶠ b in atTop, ∀ Q ∈ 𝒬, MvPolynomialAevalCondition_8 ζ b Q :=
  ⟨⋃ Q ∈ 𝒬, (fun m => Q.coeff m) '' Q.support, f.biUnion fun Q _ => Q.support.finite_toSet.image _, fun _ _ h =>
    (eventually_all_finite f).2 fun _ k => atTopInProof_34 fun m u => h (Set.mem_biUnion k ⟨m, u, rfl⟩)⟩
def CutOutInWeightImpl (S : Set (V r)) : Prop :=
  ∀ p ∈ S, ∀ p', (∀ Q, (∀ x ∈ S, eval x Q = 0) → eval p' Q = 0) → (∀ i, p i ≠ 0 → p' i ≠ 0) → p' ∈ S
theorem aevalIff_12 {S : Set (V r)} (h : CutOutInWeightImpl S) : ∃ Z : Set ℂ, Z.Finite ∧ ∀ s (ζ : V s), Z ⊆ Set.range ζ → ∀ᶠ b in atTop, EvalMatrixSingleCondition ζ b S := by
  obtain ⟨G, e⟩ := IsNoetherian.noetherian (⨅ x ∈ S, RingHom.ker (eval x) : Ideal (MvPolynomial (Fin r) ℂ))
  obtain ⟨Z, f, k⟩ := existsRangeAtTop (G.finite_toSet.union (Set.finite_range (X : Fin r → MvPolynomial (Fin r) ℂ)))
  have m : ∀ Q, Q ∈ Submodule.span (MvPolynomial (Fin r) ℂ) (G : Set (MvPolynomial (Fin r) ℂ)) ↔ ∀ x ∈ S, eval x Q = 0 := fun Q => by
    rw [e]
    simp only [Submodule.mem_iInf, RingHom.mem_ker]
  refine ⟨Z, f, fun s ζ u => (k s ζ u).mono fun b v p w p' q => h p w p' (fun Q z => ?_) fun i n z => n ?_⟩
  · exact (Submodule.span_le (p := RingHom.ker (eval p'))).2
      (fun g t => (q g (v g (.inl t))).1 ((m g).1 (Submodule.subset_span t) p w)) ((m Q).2 z)
  · simpa [z] using q _ (v _ (.inr ⟨i, rfl⟩))
theorem mvPowerSeriesDvdDiagonal [Fintype κ] {P : MvPolynomial κ ℂ} {k : ℕ} (h : P.IsHomogeneous k) (s : ℂ) (x : κ → ℂ) : eval (s • x) P = s ^ k * eval x P := by
  obtain ⟨ι, _, c, a, e⟩ := AdelicGaloisAction.DeprecatedSepTheory.existsNumberFieldFinrank h
  rw [e, e, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Pi.smul_apply, smul_eq_mul, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  ring
theorem erImpl (v : V r) (v' : V r') (Q : MvPolynomial (Fin r') ℂ) : eval (Fin.append v v') (rename (Fin.natAdd r) Q) = eval v' Q := by
  rw [eval_rename]
  exact congrArg (eval · Q) (funext (Fin.append_right v v'))
theorem aevalEqRange {A : Type} {Y : Set A} {θ : A → V r} {θ' : A → V r'} {𝒯 finiteSet} {k j : ℕ} (m : SiegelModularVarieties.F.ModelInProof Y θ 𝒯) (m' : SiegelModularVarieties.F.ModelInProof Y θ' finiteSet)
    {P : Fin r → Fin r → MvPolynomial (Fin r') ℂ} (h : ∀ a c, (P a c).IsHomogeneous k)
    (h' : ∀ a c, ∀ y ∈ Y, θ y a ^ j * θ y c = eval (θ' y) (P a c)) : CutOutInWeightImpl {p | ∃ u u', MatrixCardCondition Y θ θ' (u, u') ∧ p = Fin.append u u'} := by
  rintro _ ⟨u, u', ⟨y, hy, s, s', s0, hValueNeZero_29, e⟩, rfl⟩ p' z n
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
  obtain ⟨v, v', rfl⟩ : ∃ v v', p' = Fin.append v v' := ⟨_, _, Fin.append_castAdd_natAdd.symm⟩
  have nlImpl : ∀ i, θ y i ≠ 0 → v i ≠ 0 := fun i h => by simpa using n (Fin.castAdd _ i) (by simpa [s0] using h)
  have finrankEqProd : ∀ i, θ' y i ≠ 0 → v' i ≠ 0 := fun i h => by simpa using n (Fin.natAdd _ i) (by simpa [hValueNeZero_29] using h)
  have ev : ∀ x ∈ Y, ∀ (w : V r) (t : ℂ) a c, eval (Fin.append w (t • θ' x)) (rename (Fin.natAdd r) (P a c)) =
      t ^ k * (θ x a ^ j * θ x c) := fun x hx w t a c => by rw [erImpl, mvPowerSeriesDvdDiagonal (h a c), h' a c x hx]
  obtain ⟨y', hy', t, t0, rfl⟩ := m'.image v' (Function.ne_iff.2 ((Function.ne_iff.1 (m'.ne y hy)).imp finrankEqProd))
    ((m'.aevalIdentity_3 y hy).imp fun T h => ⟨h.1, Finset.prod_ne_zero_iff.2 fun i k => finrankEqProd i (Finset.prod_ne_zero_iff.1 h.2 i k)⟩)
    fun l Q q w => (erImpl v _ _).symm.trans (z _ (by
      rintro _ ⟨_, _, ⟨x, hx, a, a', -, -, e⟩, rfl⟩
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
      rw [erImpl, mvPowerSeriesDvdDiagonal q, w x hx, mul_zero]))
  obtain ⟨a, ha : θ y' a ≠ 0⟩ := Function.ne_iff.1 (m.ne y' hy')
  have q : ∀ c, v c = v a / θ y' a * θ y' c := fun c => by
    have := z (X (Fin.castAdd r' c) * rename (Fin.natAdd r) (P a a) - X (Fin.castAdd r' a) * rename (Fin.natAdd r) (P a c)) (by
      rintro _ ⟨_, _, ⟨x, hx, b, b', -, -, e⟩, rfl⟩
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
      simp only [map_sub, map_mul, eval_X, Fin.append_left, ev x hx, Pi.smul_apply, smul_eq_mul]
      ring)
    simp only [map_sub, map_mul, eval_X, Fin.append_left, ev y' hy'] at this
    rw [div_mul_eq_mul_div, eq_div_iff ha]
    exact mul_left_cancel₀ (mul_ne_zero (pow_ne_zero k t0) (pow_ne_zero j ha)) (by linear_combination this)
  obtain ⟨i, hi⟩ := Function.ne_iff.1 (m.ne y hy)
  exact ⟨v, _, ⟨y', hy', v a / θ y' a, t, fun n0 => nlImpl i hi ((q i).trans (by rw [n0, zero_mul])), t0, Prod.ext (funext q) rfl⟩, rfl⟩
end

theorem logBound_20 {ε η B J g T φ E : ℝ} {k j : ℕ} (j0Impl : 0 < j) (ε0 : 0 < ε) (hValuePos_3 : 0 < η) (J0Impl : 0 ≤ J) (g0Impl : 0 ≤ g) (h1 : ε * J ^ j ≤ φ)
    (h2 : φ ^ k ≤ B * T ^ j) (h3 : η ≤ g * J ^ 2) (E1Impl : 1 ≤ E) (E2 : B ^ 2 / ((ε ^ k) ^ 2 * η ^ (k * j)) ≤ E) :
    1 ≤ E * (T ^ 2 * g ^ k) := by
  have n0 : 0 ≤ T ^ 2 * g ^ k := by positivity
  rcases le_total 1 (T ^ 2 * g ^ k) with l | l
  · exact one_le_mul_of_one_le_of_one_le E1Impl l
  refine le_trans ?_ (mul_le_mul_of_nonneg_right E2 n0)
  rw [div_mul_eq_mul_div, one_le_div (by positivity)]
  calc _ ≤ (ε ^ k) ^ 2 * (g * J ^ 2) ^ (k * j) := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hValuePos_3.le h3 _) (sq_nonneg _)
    _ = ((ε * J ^ j) ^ k) ^ 2 * g ^ (k * j) := by ring
    _ ≤ (B * T ^ j) ^ 2 * g ^ (k * j) := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity)
      ((pow_le_pow_left₀ (by positivity) h1 k).trans h2) 2) (by positivity)
    _ = B ^ 2 * (T ^ 2 * g ^ k) ^ j := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_of_le_one n0 l j0Impl.ne') (sq_nonneg _)
variable {D : Dt} {M k r : ℕ} {θ : MatrixMvPolynomialCondition D.n ℝ → V r}
theorem subringInProof_97 {a a' f} (h : D.subringInProof_4 M a f) (e : a = a') : D.subringInProof_4 M a' f := e ▸ h
theorem cIdentity_32 (w : mvPolynomialInProof_2.submoduleInProof_3 D M θ k) (i) : D.subringInProof_4 M k (θ · i) :=
  subringInProof_97 ((w.2 1 _).2 ⟨X i, isHomogeneous_X _ _, fun _ _ => (eval_X _).symm⟩) (mul_one k)
theorem cardBound_12 (ixImpl : mvPolynomialInProof_2.OneCardCondition) (M0 : 0 < M) : ∀ᶠ b in atTop, ∀ γ ∈ D.subMembership 3, ∃ t, subringMvPolynomial b t ∧ t⁻¹ * γ ∈ D.subMembership M := by
  have := ((ixImpl D).1 M M0).2
  filter_upwards [eventually_all.2 fun q : D.subMembership 1 ⧸ (D.subMembership M).subgroupOf (D.subMembership 1) => eventually_all.2 fun i => eventually_all.2 fun j =>
    (nz |q.out.1.1 i j|).and (nz |q.out.1⁻¹.1 i j|)] with b h γ m
  exact ⟨_, h _, Subgroup.mem_subgroupOf.1 (QuotientGroup.eq.1 (QuotientGroup.out_eq'
    (QuotientGroup.mk ⟨γ, ((ixImpl D).1 3 three_pos).1 m⟩ : D.subMembership 1 ⧸ (D.subMembership M).subgroupOf (D.subMembership 1))))⟩
variable (cn : AutomorphicForms.BasisAevalIdentityCondition) (subringInProof_501 : AutomorphicForms.SubalgebraCastGtCondition)
include cn subringInProof_501
theorem isUnitComap (w : mvPolynomialInProof_2.submoduleInProof_3 D M θ k) (a : D.IsCompactIndLinearIndependentYData) (h : ∃ j f, 0 < j ∧ D.subringInProof_4 M j f ∧ AutomorphicForms.SubmoduleCondition a j f) :
    ∀ᶠ E : ℝ in atTop, ∀ y ∈ a.set, 1 ≤ E * (‖θ y‖ ^ 2 * cardEqT D y ^ k) := by
  obtain ⟨j, f, j0Impl, isHomogeneousIdentity, ε, ε0, lo⟩ := h
  obtain ⟨P, p, e⟩ := (w.2 j _).1 (subringInProof_97 (AutomorphicForms.Y.subringGtPow subringInProof_501 isHomogeneousIdentity k) (mul_comm j k))
  obtain ⟨B, -, hB⟩ := AdelicGaloisAction.DeprecatedSepTheory.logHeightBound p
  obtain ⟨R, hR⟩ := a.existsValuationSubringAlgebraMap.1.isBounded.exists_norm_le
  obtain ⟨η, hValuePos_3, -, hη⟩ := Z.idealMvPolynomial_2.existsInvLeOneOfOneLeInvLeIffOneLe cn D R
  filter_upwards [eventually_ge_atTop 1, eventually_ge_atTop (B ^ 2 / ((ε ^ k) ^ 2 * η ^ (k * j)))] with E E1Impl E2
  rintro y ⟨t, t0, x, hx, tr⟩
  have im : ∀ j, 0 ≤ (Complex.I * t j).im := fun j => by simpa using t0 j
  exact logBound_20 j0Impl ε0 hValuePos_3 (norm_nonneg _) (norm_nonneg _) (lo x hx _ y im tr) (((norm_pow _ _).symm.trans (congrArg _ (e y tr.1))).trans_le (hB _))
    ((hη x (a.existsValuationSubringAlgebraMap.2 hx) (hR x hx)).trans (AutomorphicForms.Y.low L.comapIdentityConnectedComponentIn a cn im (a.existsValuationSubringAlgebraMap.2 hx) tr)) E1Impl E2
theorem prodIdentity_5 (bp : AutomorphicForms.SubmoduleSubmoduleSubringCondition) (fractionRingAlgebraMap : PureShimura.SubmoduleIsHomogeneousCondition) (w : mvPolynomialInProof_2.submoduleInProof_3 D 3 θ k) : ∃ E : ℝ, ∀ y ∈ D.X, 1 ≤ E * ‖θ y‖ := by
  obtain ⟨c, PP, c0, red⟩ := fractionRingAlgebraMap D
  obtain ⟨_, _, g, -⟩ := (cn D).2.2.2.2
  choose 𝒞 fin evalEqFderiv lo using fun P => bp D 3 P c ⊤ D.y₀ three_pos c0 ⟨AutomorphicForms.P.mvPolynomialEqSum, fun _ _ _ _ => trivial, fun _ _ => L.yMemSubmodule⟩
  obtain ⟨E, E1Impl, hE⟩ := ((eventually_ge_atTop (1 : ℝ)).and ((eventually_all_finset PP).2 fun P _ =>
    (eventually_all_finite (fin P)).2 fun a m => isUnitComap cn subringInProof_501 w a (lo P a m).2.2)).exists
  refine ⟨E, fun y m => ?_⟩
  obtain ⟨γ, p, P, q, u⟩ := red y m
  obtain ⟨a, v, v'⟩ := evalEqFderiv P _ ⟨u.1, L.yMemSubmodule⟩ u
  have e : ‖θ (arithmeticAction γ y)‖ ^ 2 * cardEqT D (arithmeticAction γ y) ^ k = ‖θ y‖ ^ 2 * cardEqT D y ^ k := by
    rw [show θ (arithmeticAction γ y) = D.castGt (AutomorphicForms.adjoinEqA D γ) y ^ k • θ y from funext fun i => (cIdentity_32 w i).2 γ p y m, ← (AutomorphicForms.P.valuationSubringValuation cn (Z.idealMvPolynomial_2.subgroupEquiv_2 p) m).2.2,
      norm_smul, norm_pow]
    ring
  refine le_of_sq_le_sq ((one_pow 2).trans_le ((hE P q a v _ v').trans ?_)) (by positivity)
  rw [e, mul_pow]
  exact mul_le_mul (le_self_pow₀ E1Impl two_ne_zero) (mul_le_of_le_one_right (sq_nonneg _) (pow_le_one₀ (g y m).1.le (g y m).2.1))
    (mul_nonneg (sq_nonneg _) (pow_nonneg (g y m).1.le k)) (sq_nonneg _)

theorem mulNeZeroIffMapMulNe (bp : AutomorphicForms.SubmoduleSubmoduleSubringCondition) (fractionRingAlgebraMap : PureShimura.SubmoduleIsHomogeneousCondition) (wr : MonodromyFramework.SubringMatrixCondition) (ixImpl : mvPolynomialInProof_2.OneCardCondition) (matrixIdentity_5 : H.ExpSpanBoundCondition) (ge : ClosedConditionSubmoduleCondition_2) : SubalgebraCondition_15 := fun D C M M0 d => by
  obtain ⟨K, g⟩ := ge D
  have b3Impl := (C.base 3 three_pos dvd_rfl).1
  have bM := (C.base M M0 d).1
  have lv : D.subMembership M ≤ D.subMembership 3 := Subgroup.closure_mono fun _ u => ⟨u.1, fun i l => (Int.natCast_dvd_natCast.2 d).trans (u.2 i l)⟩
  obtain ⟨k, w⟩ := b3Impl.full
  obtain ⟨k', mvPolynomialInProof, w'⟩ := bM.full
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero mvPolynomialInProof.ne'
  choose Q hq eq using fun J : Fin (K.N + 1) → Fin (C.r 3) => (w.2 (k * (K.N + 1) + 1) _).1 (subringInProof_97 (AutomorphicForms.Y.subringGtPow subringInProof_501
    (wr D K.toMatrixIsOpenConvexIsConnectedData 3 k (fun i x => C.θ 3 x (J i)) fun i => cIdentity_32 w (J i)) k) (by ring))
  choose P hp epImpl using fun a c => (w' k fun y => C.θ 3 y a ^ j * C.θ 3 y c).1 (subringInProof_97 (M := M) (a := k * (j + 1)) (And.imp_right
    (fun h γ m => h γ (lv m))
      ((w.2 (j + 1) _).2 ⟨X a ^ j * X c, (isHomogeneous_X_pow a j).mul (isHomogeneous_X _ _), fun _ _ => by simp⟩)) (mul_comm _ _))
  obtain ⟨Z, f, z⟩ := existsRangeAtTop (Set.finite_range Q)
  obtain ⟨Z', f', z'⟩ := aevalIff_12 (aevalEqRange b3Impl.model bM.model hp epImpl)
  obtain ⟨s, ζ, -, e⟩ := (f.union f').fin_param
  obtain ⟨B, n, -, up⟩ := PureShimura.Z.idealMvPolynomial_2.intermediateFieldInProof_30 b3Impl.differentiableAtGtTop
  obtain ⟨E, lo⟩ := prodIdentity_5 cn subringInProof_501 bp fractionRingAlgebraMap w
  obtain ⟨c, hc⟩ := matrixIdentity_5 D C
  refine ⟨K, s, ζ, Eventually.exists (f := atTop) ?_⟩
  filter_upwards [g, eventually_ge_atTop M, eventually_ge_atTop (C.r 3), eventually_ge_atTop (C.r M), eventually_ge_atTop k,
    z s ζ (Set.subset_union_left.trans e.ge), z' s ζ (Set.subset_union_right.trans e.ge), ev (n := D.n) B n, ev (n := D.n) E 0, finrankEqProd c,
    cardBound_12 (D := D) ixImpl M0] with b g l1 l2Impl expLeNorm logLeMul z z' u1 primrecGtUnpair wittVector co
  exact ⟨⟨g.1.smImpl.1, g.1.smImpl.2, ⟨M0, d, l1⟩, l2Impl, expLeNorm, g.2⟩, ⟨k, logLeMul, w, 1, Q, by rw [norm_one, mul_one]; exact Nat.one_le_cast.2 (M0.trans_le l1),
    fun J => ⟨hq J, z _ ⟨J, rfl⟩, fun y m => (eq J y m).trans (one_mul _).symm⟩⟩, ⟨fun y m => ⟨(up y m).trans (u1 y), (lo y m).trans
      (mul_le_mul_of_nonneg_right (le_of_eq_of_le (by rw [pow_zero, mul_one]) (primrecGtUnpair y)) (norm_nonneg _))⟩, fun y m Y ContainsSpecialLinearPtsCondition h =>
        (hc y m Y ContainsSpecialLinearPtsCondition h).imp fun γ v => ⟨v.1, v.2.trans (mul_le_mul_of_nonneg_right wittVector (by positivity))⟩⟩, co, z'⟩

end PureShimuraBounds.AppendBijTheory.ExistsNormLeOneLeDivTheory
