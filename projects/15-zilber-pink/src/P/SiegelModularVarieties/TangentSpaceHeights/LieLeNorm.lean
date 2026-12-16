import P.SiegelModularVarieties.TangentSpaceHeights.GermUltrafilter
set_option autoImplicit false
noncomputable section
namespace OptimalSubvarieties.ThetaGaloisOrbits.AffineHeightSubfieldCondition
open Matrix Complex SiegelModularVarieties Filter Topology
open Real (posLog)
open MvPolynomial (aeval)
variable {g r M : ℕ} {X : Type} [Fintype X]

theorem mvPolynomialInProof_506 {e w w' a b c : ℂ} (h : a - b = w) (h' : w' = w) : e * w' + e * (b + c) = e * (a + c) := by
  rw [h', ← h]; ring
abbrev CanonicalHeightsSubMembership (g r M : ℕ) (X : Type) := (Ox r × Bool × Option (Fin 4 × toLexInProof g M)) ⊕ X ⊕ X ⊕ X
section
variable (c₀ : Ox r → toLexInProof g M) (e : X → Ox r → ℤ)
def comapIffValuation (T Δ : Pt (g + r)) (S : Pt r) (s : ℂ) : CanonicalHeightsSubMembership g r M X → ℂ :=
  Sum.elim (fun p => mvPowerSeriesDegree (mvPolynomialInProof_7 M) (matrixIdentity_3 M (c₀ none) (rankLeMinpoly T)) (cond p.2.1 (derivLogDeriv M (rankLeMinpoly T) (c₀ none) 0 (valueNonpos Δ p.1)) 0)
      (fun c => tendstoGtAtTop_2 M (rankLeMinpoly T) c (valueNonpos T p.1 + s • valueNonpos Δ p.1) / tendstoGtAtTop_2 M (rankLeMinpoly T) (c₀ p.1) (valueNonpos T p.1 + s • valueNonpos Δ p.1)) p.2.2)
    (Sum.elim (fun χ => genIdentity c₀ e (constantCoeffEqAlgebraMap T Δ S s) (.inr χ)) (Sum.elim (fun χ => ∑ o, e χ o * pImpl M T Δ (c₀ o) o (atTopElim S o) s)
      fun χ => ∑ o, e χ o * (hasDerivAtGtEval M (rankLeMinpoly T) (c₀ none) 0 (valueNonpos Δ o) + 2 * Real.pi * I * (2 * atTopElim S o))))
def filterInProof_4 (𝒟 : toLexInProof g M → toLexInProof g M → toLexInProof g M → MvPolynomialMulIdentityCondition g M) (W : toLexInProof g M → MvPolynomialMulIdentityCondition g M) : CanonicalHeightsSubMembership g r M X → MvPolynomial (CanonicalHeightsSubMembership g r M X) ℚ :=
  Sum.elim (fun p => p.2.2.elim 0 fun i => ![0, 0, 0, ∑ b, MvPolynomial.rename (fun j => .inl (p.1, false, j))
      (𝒟 (c₀ p.1) i.2 b) * MvPolynomial.X (.inl (p.1, true, some (2, b)))] i.1)
    (Sum.elim (fun χ => MvPolynomial.X (.inr (.inl χ)) * MvPolynomial.X (.inr (.inr (.inl χ))))
      (Sum.elim (fun χ => ∑ o, e χ o * MvPolynomial.rename (fun j => .inl (o, true, j)) (W (c₀ o)) +
        MvPolynomial.X (.inr (.inr (.inr χ)))) fun _ => 0))
def lieLeNorm : elimAddCases g r M ⊕ X → CanonicalHeightsSubMembership g r M X := Sum.elim (fun p => .inl (p.1, true, some (3, p.2))) fun χ => .inr (.inl χ)
variable {T Δ : Pt (g + r)} {S : Pt r} (hT : T ∈ detEqUniv g r) (hΔ : Δ.IsSymm ∧ rankLeMinpoly Δ = 0) (hS : S.IsSymm)
include hT hΔ hS
omit [Fintype X] in
theorem genIdentityIdentity (s : ℂ) : comapIffValuation c₀ e T Δ S s ∘ lieLeNorm = genIdentity c₀ e (constantCoeffEqAlgebraMap T Δ S s) := by
  funext j
  rcases j with ⟨o, c⟩ | χ
  · exact (valueNonposIdentity hT hΔ hS s o c _).symm
  · rfl
omit [Fintype X] hΔ hS in
theorem hasDerivAtValueNonpos {s : ℂ} {o : Ox r} {c : toLexInProof g M} (h : tendstoGtAtTop_2 M (rankLeMinpoly T) c (valueNonpos T o + s • valueNonpos Δ o) ≠ 0) (a : ℂ) :
    HasDerivAt (pImpl M T Δ c o a) (hasDerivAtGtEval M (rankLeMinpoly T) c (valueNonpos T o + s • valueNonpos Δ o) (valueNonpos Δ o) + 2 * Real.pi * I * (2 * a)) s :=
  (hasDerivAtInProof_2 hT.2 _ _ h).add ((((((hasDerivAt_id s).const_mul 2).mul_const a).const_add _).const_mul _).congr_deriv
    (by rw [mul_one]))
omit [Fintype X] in
theorem hasDerivAtGtGenIdentity {s : ℂ} (h : ∀ o, tendstoGtAtTop_2 M (rankLeMinpoly T) (c₀ o) (valueNonpos T o + s • valueNonpos Δ o) ≠ 0) (χ : X) :
    HasDerivAt (fun s => genIdentity c₀ e (constantCoeffEqAlgebraMap T Δ S s) (.inr χ))
      (genIdentity c₀ e (constantCoeffEqAlgebraMap T Δ S s) (.inr χ) * ∑ o, e χ o * pImpl M T Δ (c₀ o) o (atTopElim S o) s) s :=
  hasDerivAtGtSum_5 Finset.univ (fun o s => OptimalSubvarieties.co M (constantCoeffEqAlgebraMap T Δ S s) (o, c₀ o)) (e χ) _
    (fun o => by rw [(differentiableOnGtBall hT hΔ.1 hΔ.2 hS s).2]; exact mul_ne_zero (h o) (ThetaGaloisAction.valueNeZero _)) fun o => hasDerivAtGtMul_3 hT hΔ hS (h o)
omit [Fintype X] in
theorem expIdentity_11 {𝒟 W} (jt : mvPolynomialWittVector_2 (rankLeMinpoly T) (c₀ none) 𝒟 W) {s : ℂ} (h : ∀ o, tendstoGtAtTop_2 M (rankLeMinpoly T) (c₀ o) (valueNonpos T o + s • valueNonpos Δ o) ≠ 0) (j) :
    HasDerivAt (fun s => comapIffValuation c₀ e T Δ S s j) (aeval (comapIffValuation c₀ e T Δ S s) (filterInProof_4 c₀ e 𝒟 W j)) s := by
  have z := (map_zero (aeval (R := ℚ) (comapIffValuation c₀ e T Δ S s))).symm
  rcases j with ⟨o, b, _ | ⟨i, c⟩⟩ | χ | χ | χ
  · exact (hasDerivAt_const s _).congr_deriv z
  · fin_cases i
    iterate 3 exact (hasDerivAt_const s _).congr_deriv z
    refine (hasDerivAtGtAdd hT.2 _ _ (h o) c).congr_deriv (((jt _ _ _ (h o)).1 c).trans ((map_sum _ _ _).trans
      (Finset.sum_congr rfl fun b _ => ?_)).symm)
    rw [map_mul, MvPolynomial.aeval_rename, MvPolynomial.aeval_X]
    rfl
  · refine (hasDerivAtGtGenIdentity c₀ e hT hΔ hS h χ).congr_deriv ((map_mul _ _ _).trans ?_).symm
    rw [MvPolynomial.aeval_X, MvPolynomial.aeval_X]
    rfl
  · refine (HasDerivAt.fun_sum fun o _ => (hasDerivAtValueNonpos hT (h o) _).const_mul _).congr_deriv ((map_add _ _ _).trans ?_).symm
    rw [MvPolynomial.aeval_X, map_sum]
    refine Finset.sum_add_distrib.symm.trans (Finset.sum_congr rfl fun o _ => ?_)
    rw [map_mul, map_intCast, MvPolynomial.aeval_rename]
    exact mvPolynomialInProof_506 (jt _ _ (valueNonpos Δ o) (h o)).2 (congrArg (fun x => aeval x (W (c₀ o))) (funext fun _ => rfl))
  · exact (hasDerivAt_const s _).congr_deriv z
end

variable {S : UltrafilterNumberFieldPosGermData} {D : CardSubMembershipCondition S (Ox r) (toLexInProof g M) X} {T : ℕ → Pt (g + r)} {𝒟 : toLexInProof g M → toLexInProof g M → toLexInProof g M → MvPolynomialMulIdentityCondition g M}
  {δ : D.PolynomialIdentityCondition} {Δ : ℕ → Pt (g + r)}
theorem SubmoduleParSubalgebraMatrixBindData.totalDegreeEqTrace (L : SubmoduleParSubalgebraMatrixBindData D T 𝒟) (G : submoduleInProof_49 T δ Δ) (h1 : ∀ o b, δ (D.submoduleInProof δ o b) = 0) (h2 : ∀ χ, δ (D.adjugateEqDet δ χ) = 0) :
    ∃ Z : ℕ → Pt r, (∀ m, (Z m).IsSymm) ∧ ∀ j, (fun s m => comapIffValuation D.c₀ D.e (T m) (Δ m) (Z m) s j) ∈ subringInProof_7 δ := by
  have k : ∀ o, ∃ a : ℕ → ℂ, (o = none → a = 0) ∧
      δ (germFilter S.𝒰 fun m => pImpl M (T m) (Δ m) (D.c₀ o) o 0 0 - pImpl M (T m) (Δ m) (D.c₀ none) none 0 0) = germFilter S.𝒰 fun m =>
        hasDerivAtGtEval M (rankLeMinpoly (T m)) (D.c₀ o) (valueNonpos (T m) o) (valueNonpos (Δ m) o) + 2 * Real.pi * I * (2 * a m) -
          hasDerivAtGtEval M (rankLeMinpoly (T m)) (D.c₀ none) (valueNonpos (T m) none) (valueNonpos (Δ m) none) := fun o => by
    by_cases e : o = none
    · subst e
      refine ⟨0, fun _ => rfl, ?_⟩
      simp only [Pi.zero_apply, mul_zero, add_zero, sub_self]
      exact map_zero δ
    · obtain ⟨κ, hκ⟩ := Quot.exists_rep
        (δ (germFilter S.𝒰 fun m => pImpl M (T m) (Δ m) (D.c₀ o) o 0 0 - pImpl M (T m) (Δ m) (D.c₀ none) none 0 0))
      refine ⟨fun m => (2 * Real.pi * I)⁻¹ * (κ m - hasDerivAtGtEval M (rankLeMinpoly (T m)) (D.c₀ o) (valueNonpos (T m) o) (valueNonpos (Δ m) o) +
        hasDerivAtGtEval M (rankLeMinpoly (T m)) (D.c₀ none) (valueNonpos (T m) none) (valueNonpos (Δ m) none)) / 2, fun h => absurd h e,
        hκ.symm.trans (congrArg (germFilter S.𝒰) (funext fun m => ?_))⟩
      rw [mul_div_cancel₀ _ two_ne_zero, mul_inv_cancel_left₀ two_pi_I_ne_zero]
      ring
  choose a a0 ha using k
  choose Z hZImpl hq using fun m => isSymmIdentity (a · m) (congrFun (a0 none rfl) m)
  have z : ∀ m o, tendstoGtAtTop_2 M (rankLeMinpoly (T m)) (D.c₀ o) (valueNonpos (T m) o + (0 : ℂ) • valueNonpos (Δ m) o) ≠ 0 :=
    fun m o => by rw [zero_smul, add_zero]; exact L.valueNonposIff.2 (L.ne m o)
  have subfieldInProof_4 : ∀ χ, germFilter S.𝒰 (fun m => ∑ o, D.e χ o * pImpl M (T m) (Δ m) (D.c₀ o) o (atTopElim (Z m) o) 0) = D.matrixIdentity_10 δ (D.l χ) := fun χ => by
    rw [L.matrixIdentity_10 G, ← germFilterIdentity_3]
    refine congrArg _ (funext fun m => ?_)
    rw [sumIdentity_234 _ (L.sum χ)]
    simp only [pImpl, mul_zero, zero_mul]
  have hcoordEach : ∀ χ, δ (D.matrixIdentity_10 δ (D.l χ)) = germFilter S.𝒰 fun m => ∑ o, D.e χ o *
      (hasDerivAtGtEval M (rankLeMinpoly (T m)) (D.c₀ o) (valueNonpos (T m) o) (valueNonpos (Δ m) o) + 2 * Real.pi * I * (2 * atTopElim (Z m) o)) := fun χ => by
    rw [L.matrixIdentity_10 G, map_sum]
    simp only [CardSubMembershipCondition.rangeExp, ha, hq]
    rw [← germFilterIdentity_3]
    exact congrArg _ (funext fun m => sumIdentity_234 _ (L.sum χ) _ _)
  refine ⟨Z, hZImpl, ?_⟩
  rintro (⟨o, b, i⟩ | χ | χ | χ)
  · refine L.mvPolynomialMemSubring_2 G o (fun m => cond b (derivLogDeriv M (rankLeMinpoly (T m)) (D.c₀ none) 0 (valueNonpos (Δ m) o)) 0) (fun c => ?_) i
    cases b
    · exact map_zero δ
    · exact (congrArg δ (L.subringIdentity G o c)).symm.trans (h1 o c)
  · have e : toFunInvFun_3 S (D.l χ) = germFilter S.𝒰 fun m => genIdentity D.c₀ D.e (constantCoeffEqAlgebraMap (T m) (Δ m) (Z m) 0) (.inr χ) :=
      aevalIdentityIdentity_6 fun m => by rw [tIdentity]; exact L.l χ m
    have n : toFunInvFun_3 S (D.l χ) ≠ 0 := (aevalIdentityIdentity_6 (L.l χ)).trans_ne
      (germFilterNeZero fun m => Finset.prod_ne_zero_iff.2 fun o _ => zpow_ne_zero _ (L.ne m o))
    refine ⟨_, (congrArg δ e).symm.trans ?_, .of_forall fun m => hasDerivAtGtGenIdentity _ _ (L.mem m) (G.1 m) (hZImpl m) (z m) χ⟩
    refine Eq.trans ?_ (map_mul (germFilter S.𝒰) _ _).symm
    rw [← e, subfieldInProof_4, CardSubMembershipCondition.matrixIdentity_10, mul_inv_cancel_left₀ n]
  · refine ⟨_, (congrArg δ (subfieldInProof_4 χ)).trans (hcoordEach χ), .of_forall fun m =>
      (HasDerivAt.fun_sum fun o _ => (hasDerivAtValueNonpos (L.mem m) (z m o) _).const_mul _).congr_deriv ?_⟩
    simp only [zero_smul, add_zero]
  · suffices e : germFilter S.𝒰 (fun m => ∑ o, D.e χ o * (hasDerivAtGtEval M (rankLeMinpoly (T m)) (D.c₀ none) 0 (valueNonpos (Δ m) o) +
        2 * Real.pi * I * (2 * atTopElim (Z m) o))) = D.adjugateEqDet δ χ from
      ⟨0, ((congrArg δ e).trans (h2 χ)).trans (map_zero _).symm, .of_forall fun m => hasDerivAt_const _ _⟩
    rw [CardSubMembershipCondition.adjugateEqDet, hcoordEach]
    simp only [fun o => L.mvPolynomialInProof_42 G o (L.ne · o)]
    rw [← germFilterIdentity_3, ← map_sub]
    refine congrArg _ (funext fun m => ?_)
    rw [Pi.sub_apply, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun o _ => by ring

theorem SubmoduleParSubalgebraMatrixBindData.aevalIff_8 (L : SubmoduleParSubalgebraMatrixBindData D T 𝒟) (G : submoduleInProof_49 T δ Δ) (flow : UltrafilterSubfieldCondition) (K : Subfield ℂ) (hK : ∀ a ∈ K, germFilter S.𝒰 (fun _ => a) ∈ D.k₀)
    (h1 : ∀ o b, δ (D.submoduleInProof δ o b) = 0) (h2 : ∀ χ, δ (D.adjugateEqDet δ χ) = 0) : ∃ Z : ℕ → Pt r, (∀ m, (Z m).IsSymm) ∧
      (∀ j, (fun s m => genIdentity D.c₀ D.e (constantCoeffEqAlgebraMap (T m) (Δ m) (Z m) s) j) ∈ subringInProof_7 δ) ∧ ∀ᶠ m in (S.𝒰 : Filter ℕ),
        ∀ f : MvPolynomial (elimAddCases g r M ⊕ X) K, (∀ m, aeval (genIdentity D.c₀ D.e (T m)) f = 0) →
          ∀ᶠ s in 𝓝 (0 : ℂ), aeval (genIdentity D.c₀ D.e (constantCoeffEqAlgebraMap (T m) (Δ m) (Z m) s)) f = 0 := by
  obtain ⟨Z, hZImpl, tr⟩ := L.totalDegreeEqTrace G h1 h2
  have ci := fun m => genIdentityIdentity D.c₀ D.e (L.mem m) (G.1 m) (hZImpl m)
  have primrecSucc : ∀ m, ∀ᶠ s in 𝓝 (0 : ℂ), HasDerivAt (comapIffValuation D.c₀ D.e (T m) (Δ m) (Z m)) (fun j =>
      aeval (comapIffValuation D.c₀ D.e (T m) (Δ m) (Z m) s) (MvPolynomial.map (algebraMap ℚ K) (filterInProof_4 D.c₀ D.e 𝒟 D.W j))) s := fun m =>
    (eventually_all.2 fun o => valueNeZero_13 (L.mem m).2 _ (valueNonpos (Δ m) o) (L.valueNonposIff.2 (L.ne m o))).mono fun s hs =>
      hasDerivAt_pi.2 fun j => (expIdentity_11 _ _ (L.mem m) (G.1 m) (hZImpl m) (L.jt m) hs j).congr_deriv
        (MvPolynomial.aeval_map_algebraMap K _ _).symm
  refine ⟨Z, hZImpl, fun j => ?_, (flow S.𝒰 K _ (fun m => comapIffValuation D.c₀ D.e (T m) (Δ m) (Z m) 0) _ (δ.restrictScalars ℤ)
    {f | ∀ m, aeval (comapIffValuation D.c₀ D.e (T m) (Δ m) (Z m) 0) f = 0} (fun a ha => CardSubMembershipCondition.toSubringInProof δ (hK a ha))
    (fun j => germFilterIdentity (tr j) (.of_forall fun m => hasDerivAt_pi.1 (primrecSucc m).self_of_nhds j)) fun _ h => h).mono
      fun m hm f hf => ?_⟩
  · simp only [← ci]
    exact tr (lieLeNorm j)
  · refine (hm _ (analyticAt_iff_eventually_differentiableAt.2 ((primrecSucc m).mono fun s h => h.differentiableAt)) rfl (primrecSucc m)
      (MvPolynomial.rename lieLeNorm f) fun m => ?_).mono fun s h => ?_
    · rw [MvPolynomial.aeval_rename, ci, tIdentity, hf]
    · rwa [MvPolynomial.aeval_rename, ci] at h

end OptimalSubvarieties.ThetaGaloisOrbits.AffineHeightSubfieldCondition
