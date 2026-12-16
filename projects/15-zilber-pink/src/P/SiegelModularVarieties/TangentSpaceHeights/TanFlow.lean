import P.SiegelModularVarieties.TangentSpaceHeights.LieLeNorm
import P.SiegelModularVarieties.TangentSpaceHeights.SMemEval
set_option autoImplicit false
noncomputable section
namespace OptimalSubvarieties.ThetaGaloisOrbits.AffineHeightSubfieldCondition
open Matrix Complex SiegelModularVarieties Filter Topology
open Real (posLog)
open MvPolynomial (aeval)
variable {g r M : ℕ} {X : Type} [Fintype X]

def ValueNonposPosLogCondition (c₀ : toLexInProof g M) (T : Pt (g + r)) (k : snocLast) (o : Ox r) (ω : toLexInProof g M → k) (d : toLexInProof g M → toLexInProof g M → k) : Prop :=
  ∃ w, (∀ b, (ω b : ℂ) = derivLogDeriv M (rankLeMinpoly T) c₀ 0 w b) ∧ ∀ c c', OptimalSubvarieties.co M T (o, c) ≠ 0 → (d c c' : ℂ) = derivLogDeriv M (rankLeMinpoly T) c (valueNonpos T o) w c'
theorem posLogLeLog {x E : ℝ} (hE : 1 ≤ E) (h0 : 0 ≤ x) (h : x ≤ E) : posLog x ≤ Real.log E := by
  rw [Real.posLog_eq_log_max_one h0]
  exact Real.log_le_log (by positivity) (max_le hE h)
theorem aevalMemAdjoin {ι G : Type} [Field G] [CharZero G] (K : Subfield G) {x : ι → G} (h : ∀ i, x i ∈ K)
    (P : MvPolynomial ι ℚ) : aeval x P ∈ K := by
  induction P using MvPolynomial.induction_on with
  | C a => rw [MvPolynomial.aeval_C, eq_ratCast]; exact SubfieldClass.ratCast_mem _ a
  | add p q hp hq => rw [map_add]; exact add_mem hp hq
  | mul_X p i hp => rw [map_mul, MvPolynomial.aeval_X]; exact mul_mem hp (h i)
theorem isUnitIdentity {k : snocLast} (v : AbsoluteValue k ℝ) (V : ValuationSubring ℂ) (h : ∀ p : k, (p : ℂ) ∈ V ↔ v p ≤ 1) {z : k}
    (e : V.valuation (z : ℂ) = 1) : v z = 1 := by
  have z0 : z ≠ 0 := by
    rintro rfl
    simp at e
  have a := (h z⁻¹).1 ((V.valuation_le_one_iff _).1 (by
    rw [show ((z⁻¹ : k) : ℂ) = (z : ℂ)⁻¹ from rfl, map_inv₀, e, inv_one]))
  rw [map_inv₀] at a
  exact le_antisymm ((h z).1 ((V.valuation_le_one_iff _).1 e.le)) ((inv_le_one₀ (v.pos z0)).1 a)

variable {S : UltrafilterNumberFieldPosGermData} {D : CardSubMembershipCondition S (Ox r) (toLexInProof g M) X} {T : ℕ → Pt (g + r)} {𝒟 : toLexInProof g M → toLexInProof g M → toLexInProof g M → MvPolynomialMulIdentityCondition g M}
theorem SubmoduleParSubalgebraMatrixBindData.prodIdentity_3 (L : SubmoduleParSubalgebraMatrixBindData D T 𝒟) (χ m) {c : Ox r → toLexInProof g M} (h : OptimalSubvarieties.co M (T m) (none, c none) ≠ 0) : (D.prodIdentity_3 χ c m : ℂ) =
    ∏ μ, (OptimalSubvarieties.co M (T m) (some μ, c (some μ)) / OptimalSubvarieties.co M (T m) (none, c none)) ^ D.e χ (some μ) := by
  have e := prodIdentity_36 (fun o => OptimalSubvarieties.co M (T m) (o, c o)) _ (L.sum χ) h
  rw [Fintype.prod_option, div_self h, _root_.one_zpow, one_mul] at e
  rw [e]
  change algebraMap (S.k m) ℂ (D.l χ m * (∏ o, D.x o (c o) ^ D.e χ o) m) = _
  rw [Finset.prod_apply, map_mul, map_prod]
  refine (congrArg (· * _) (L.l χ m)).trans (Finset.prod_mul_distrib.symm.trans (Finset.prod_congr rfl fun o _ => ?_))
  rw [Pi.pow_apply, map_zpow₀, ← mul_zpow]
  exact congrArg (· ^ _) ((congrArg (_ * ·) (L.x o _ m)).trans (mul_div_cancel₀ _ (L.ne m o)))

theorem SubmoduleParSubalgebraMatrixBindData.subalgebraSubring (L : SubmoduleParSubalgebraMatrixBindData D T 𝒟) (tan : UltrafilterDerivationCondition_3 g M) (expEqSum : AbsoluteValueMvPolynomialCondition_2) (h4 : 4 ∣ M) (hM : 0 < M) {𝔲 : Sub r} (ho : ↑D.k₀ = S.o)
    (alg : ∀ x, IsAlgebraic D.k₀ (toFunInvFun_3 S x) → toFunInvFun_3 S x ∈ D.k₀) (factorialBound : ∀ a ∈ D.K, a ∈ S.idealMvPowerSeries) (pos : ∃ j, D.gen j ∉ D.k₀)
    (wt : (∀ m, @submoduleInProof_3 (S.k m) (S.existsNumberFieldFinrank m) (D.supportLeLog m) (D.w m)) ∧ Tendsto (fun m => D.w m / S.h m) S.𝒰 (𝓝 0))
    (nz : ∀ j m m', OptimalSubvarieties.co M (T m) j ≠ 0 → OptimalSubvarieties.co M (T m') j ≠ 0) (rel : ∀ m, D.Rel m = ValueNonposPosLogCondition (D.c₀ none) (T m) (S.k m))
    (supportLeLog : ∀ m, D.supportLeLog m = DimFinrankCondition M 𝔲 (T m)) (pp : ∀ χ, PpImpl 𝔲 (D.e χ)) : D.SubringLamCondition where
  o := ho
  alg := alg
  factorialBound := factorialBound
  pos := pos
  one := L.ackMembership
  nz o c m m' h := L.algebraMapDistinct_6.2 (nz _ _ _ (L.algebraMapDistinct_6.1 h))
  uniformPoints_10 χ m h := Finset.prod_ne_zero_iff.2 (fun o _ => zpow_ne_zero _ (L.ne m o)) ((L.l χ m).symm.trans (congrArg _ h))
  coeffEqSupport := L.coeffEqSupport
  wt := wt
  j1Impl := ⟨_, fun o c b => aevalMemAdjoin D.K.toSubfield (finCasesExacts_2 (· ∈ D.K) (D.K.algebraMap_mem ⟨_, L.coeffEqSupport.1⟩)
    (fun e => ⟨D.K.algebraMap_mem ⟨_, L.coeffEqSupport.2 e⟩, D.K.algebraMap_mem ⟨_, inv_mem (L.coeffEqSupport.2 e)⟩⟩) (fun _ => zero_mem _)
    fun e => CardSubMembershipCondition.evalNeZero_2 (.inl (o, e))) _, fun δ => (L.degreeEqValuation tan δ).elim fun _ G => L.j1Impl G⟩
  j2Impl δ h o c hc := (L.degreeEqValuation tan δ).elim fun _ G => L.j2Impl G h o fun m => nz _ _ _ (L.algebraMapDistinct_6.1 hc)
  hSubmoduleIdentity δ o ω d h1 h2 := by
    obtain ⟨Δ, G⟩ := L.degreeEqValuation tan δ
    have a1 := eventually_all.2 fun b => Germ.coe_eq.1 ((h1 b).trans (L.subringIdentity G o b))
    have a2 := eventually_all.2 fun c => eventually_all.2 fun c' => eventually_imp_distrib_left.2
      fun h : ∀ m, OptimalSubvarieties.co M (T m) (o, c) ≠ 0 => Germ.coe_eq.1 ((h2 c c').trans (L.diagonalEqSubmoduleZMod G o h c'))
    filter_upwards [a1, a2] with m a1 a2
    rw [rel]
    exact ⟨_, a1, fun c c' h => a2 c c' fun m' => nz _ _ _ h⟩
  absoluteValueSubmodule := by
    obtain ⟨n, hn⟩ := expEqSum g M h4 hM
    refine ⟨n * (2 + Fintype.card (toLexInProof g M) * 2), fun m v E o c hE h2 hu hc hb => ?_⟩
    have subalgebraInProof_4 : 0 < E := zero_lt_one.trans_le hE.1
    obtain ⟨A, a1, a2⟩ := hn (rankLeMinpoly (T m)) (L.mem m).2 (S.k m) (D.c₀ none) c (valueNonpos (T m) o) (D.u · m)
      (fun c' => D.x o c' m / D.x o c m) v (Real.log E) (L.ζ m ▸ (D.ζ m).2) (spanBoundIdentity (M := M) (L.mem m).1 _ ▸ L.ne m none)
      (L.valueNonposIff.2 (L.algebraMapDistinct_6.1 hc)) (fun c' => ⟨L.u c' m, L.valueNonposIdentity_2 o c c' m, hb c'⟩) (Real.log_nonneg hE.1)
      (by rw [Real.exp_log subalgebraInProof_4]; exact hE.2)
    refine ⟨A, fun b c' => (a1 b c').trans ?_, fun ω d h b => ?_⟩
    · have b1Impl := posLogLeLog hE.1 (v.nonneg _) h2
      have b2Impl := Finset.sum_le_card_nsmul Finset.univ _ _ fun e _ =>
        add_le_add (posLogLeLog hE.1 (v.nonneg _) (hu e).1) (posLogLeLog hE.1 (v.nonneg _) (hu e).2)
      rw [nsmul_eq_mul, Finset.card_univ] at b2Impl
      rw [← Real.le_log_iff_exp_le (pow_pos subalgebraInProof_4 _), Real.log_pow, Nat.cast_mul, mul_assoc]
      refine mul_le_mul_of_nonneg_left ((add_le_add (add_le_add le_rfl b1Impl) b2Impl).trans (le_of_eq ?_)) (Nat.cast_nonneg _)
      push_cast
      ring
    · rw [rel] at h
      obtain ⟨w, r1, r2⟩ := h
      refine Subtype.ext ((r1 b).trans ((a2 w b).trans ((map_sum (algebraMap (S.k m) ℂ) _ _).trans
        (Finset.sum_congr rfl fun c' _ => ?_)).symm))
      rw [← r2 c c' (L.algebraMapDistinct_6.1 hc)]
      rfl
  tor m v c χ V hb hV h := by
    refine isUnitIdentity v V hV ?_
    by_contra hn
    rw [L.prodIdentity_3 χ m (L.algebraMapDistinct_6.1 (hb none).1)] at hn
    refine h (supportLeLog m ▸ ⟨_, c, fun Z hZImpl => ?_, fun o c' => ?_, hn⟩)
    · have := (pp χ).2 Z hZImpl
      rwa [Fintype.sum_option, Option.elim_none, mul_zero, zero_add] at this
    · have := (V.valuation_le_one_iff _).2 ((hV _).2 ((hb o).2 c'))
      rwa [L.elimCard_2, map_div₀, div_le_one₀ (zero_lt_iff.2 ((map_ne_zero _).2 (L.algebraMapDistinct_6.1 (hb o).1)))] at this

theorem SubmoduleParSubalgebraMatrixBindData.fin (L : SubmoduleParSubalgebraMatrixBindData D T 𝒟) (hD : D.SubringLamCondition) [Nonempty (toLexInProof g M)] (h0 : submoduleField) (tanInProof : SubfieldDerivationCondition) (algebraicIndependentIdentity : SubfieldMatrixCondition_2) (flow : UltrafilterSubfieldCondition)
    (tan : UltrafilterDerivationCondition_3 g M) (K : Subfield ℂ) (hK : ∀ a ∈ K, germFilter S.𝒰 (fun _ => a) ∈ D.k₀)
    (h : ∀ m (Δ : Pt (g + r)) (Z : Pt r), Δ.IsSymm → rankLeMinpoly Δ = 0 → Z.IsSymm → (∀ f : MvPolynomial (elimAddCases g r M ⊕ X) K,
      (∀ m, aeval (genIdentity D.c₀ D.e (T m)) f = 0) → ∀ᶠ s in 𝓝 (0 : ℂ), aeval (genIdentity D.c₀ D.e (constantCoeffEqAlgebraMap (T m) Δ Z s)) f = 0) →
      ∀ j, ∀ᶠ s in 𝓝 (0 : ℂ), genIdentity D.c₀ D.e (constantCoeffEqAlgebraMap (T m) Δ Z s) j = genIdentity D.c₀ D.e (T m) j) : False := by
  obtain ⟨δ, ⟨j, hj⟩, h1, h2⟩ := hD.sMemEval h0 tanInProof algebraicIndependentIdentity
  obtain ⟨Δ, G⟩ := L.degreeEqValuation tan δ
  obtain ⟨Z, hZImpl, tr, ev⟩ := L.aevalIff_8 G flow K hK h1 h2
  have := germFilterIdentity (d := 0) (tr j) (ev.mono fun m hm => (hasDerivAt_const _ _).congr_of_eventuallyEq
    (h m _ _ (G.1 m).1 (G.1 m).2 (hZImpl m) hm j))
  simp only [tIdentity, map_zero] at this
  rcases j with p | χ
  · exact hj ((congrArg δ (aevalIdentityIdentity_6 (L.x p.1 p.2))).trans this)
  · exact hj ((congrArg δ (aevalIdentityIdentity_6 (L.l χ))).trans this)

end OptimalSubvarieties.ThetaGaloisOrbits.AffineHeightSubfieldCondition
