import P.SiegelModularVarieties.TangentSpaceHeights.NatAddGerm
import P.SiegelModularVarieties.TangentSpaceHeights.InvRel
import P.MixedShimuraVarieties.MixedShimuraData.ToBlocksFromBlocksN
set_option autoImplicit false
noncomputable section
namespace OptimalSubvarieties.ThetaGaloisOrbits.AffineHeightSubfieldCondition
open Matrix Complex SiegelModularVarieties Filter Topology
open Real (posLog)
open MvPolynomial (aeval)
variable {g r M : ℕ} {X : Type}

abbrev MvPolynomialMulIdentityCondition (g M : ℕ) := MvPolynomial (Option (Fin 4 × toLexInProof g M)) ℚ
def mvPolynomialWittVector_2 (τ : Pt g) (c₀ : toLexInProof g M) (𝒟 : toLexInProof g M → toLexInProof g M → toLexInProof g M → MvPolynomialMulIdentityCondition g M) (W : toLexInProof g M → MvPolynomialMulIdentityCondition g M) : Prop :=
  ∀ c₁ z v, tendstoGtAtTop_2 M τ c₁ z ≠ 0 → (∀ c, derivLogDeriv M τ c₁ z v c =
    ∑ b, aeval (mvPowerSeriesDegree (mvPolynomialInProof_7 M) (matrixIdentity_3 M c₀ τ) 0 fun e => tendstoGtAtTop_2 M τ e z / tendstoGtAtTop_2 M τ c₁ z) (𝒟 c₁ c b) * derivLogDeriv M τ c₀ 0 v b) ∧
    hasDerivAtGtEval M τ c₁ z v - hasDerivAtGtEval M τ c₀ 0 v = aeval (mvPowerSeriesDegree (mvPolynomialInProof_7 M) (matrixIdentity_3 M c₀ τ) (derivLogDeriv M τ c₀ 0 v) fun e => tendstoGtAtTop_2 M τ e z / tendstoGtAtTop_2 M τ c₁ z) (W c₁)
theorem prodIdentity_36 {ι : Type} [Fintype ι] (a : ι → ℂ) (e : ι → ℤ) (h : ∑ o, e o = 0) {n : ℂ} (hn : n ≠ 0) :
    ∏ o, (a o / n) ^ e o = ∏ o, a o ^ e o := by
  classical
  have : ∀ t : Finset ι, ∏ o ∈ t, n ^ e o = n ^ ∑ o ∈ t, e o := fun t => by
    induction t using Finset.induction_on with
    | empty => simp
    | insert a t ha ih => rw [Finset.prod_insert ha, Finset.sum_insert ha, zpow_add₀ hn, ih]
  simp only [div_zpow, Finset.prod_div_distrib, this, h, zpow_zero, div_one]
theorem sumIdentity_234 {ι A : Type} [Fintype ι] [CommRing A] (e : ι → ℤ) (h : ∑ o, e o = 0) (a : ι → A) (b : A) :
    ∑ o, (e o : A) * (a o - b) = ∑ o, (e o : A) * a o := by
  simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, ← Int.cast_sum, h, Int.cast_zero, zero_mul, sub_zero]
theorem germFilterIdentity_7 {𝒰 : Ultrafilter ℕ} (a : ℕ → ℂ) : germFilter 𝒰 a⁻¹ = (germFilter 𝒰 a)⁻¹ := rfl
theorem germFilterIdentity_8 {𝒰 : Ultrafilter ℕ} (x : ℕ → ℂ) (n : ℤ) : germFilter 𝒰 (x ^ n) = germFilter 𝒰 x ^ n := by
  cases n with
  | ofNat n => simp
  | negSucc n => rw [zpow_negSucc, zpow_negSucc, germFilterIdentity_7, map_pow]
theorem germFilterNeZero {𝒰 : Ultrafilter ℕ} {a : ℕ → ℂ} (h : ∀ m, a m ≠ 0) : germFilter 𝒰 a ≠ 0 := fun e =>
  let ⟨m, hm⟩ := (Germ.coe_eq.1 e).exists
  h m hm
theorem germFilterIdentity_6 {𝒰 : Ultrafilter ℕ} {ι : Type} [Fintype ι] (a b : ι → ℕ → ℂ) :
    germFilter 𝒰 (fun m => ∑ i, a i m * b i m) = ∑ i, germFilter 𝒰 (a i) * germFilter 𝒰 (b i) := by
  simp only [← map_mul, ← map_sum]
  exact congrArg _ (funext fun m => (Finset.sum_apply m _ fun i => a i * b i).symm)
theorem germFilterIdentity_3 {𝒰 : Ultrafilter ℕ} {ι : Type} [Fintype ι] (e : ι → ℤ) (b : ι → ℕ → ℂ) :
    germFilter 𝒰 (fun m => ∑ i, e i * b i m) = ∑ i, e i * germFilter 𝒰 (b i) :=
  (germFilterIdentity_6 (fun i => (e i : ℕ → ℂ)) b).trans (by simp only [map_intCast])
theorem germFilterEqAeval_2 {𝒰 : Ultrafilter ℕ} {C : Type} (ζ : ℕ → ℂ) (u p q : ℕ → C → ℂ) (P : MvPolynomial (Option (Fin 4 × C)) ℚ) :
    germFilter 𝒰 (fun m => aeval (mvPowerSeriesDegree (ζ m) (u m) (p m) (q m)) P) =
      aeval (mvPowerSeriesDegree (germFilter 𝒰 ζ) (fun c => germFilter 𝒰 (u · c)) (fun c => germFilter 𝒰 (p · c)) fun c => germFilter 𝒰 (q · c)) P := by
  rw [← finCasesExactsGt (germFilter 𝒰) germFilterIdentity_7, ← germFilterEqAeval]
  exact congrArg _ (funext fun m => congrArg (aeval · P) (finCasesExactsGt (fun a : ℕ → ℂ => a m) (fun _ => rfl) ζ
    (fun c m => u m c) (fun c m => p m c) fun c m => q m c).symm)
theorem subringMembership_107 {𝒰 : Ultrafilter ℕ} {F : Subfield (Germ (𝒰 : Filter ℕ) ℂ)}
    {δ : Derivation F (Germ (𝒰 : Filter ℕ) ℂ) (Germ (𝒰 : Filter ℕ) ℂ)} {C : Type} {ζ : ℂ} {u p : ℕ → C → ℂ}
    {q : ℂ → ℕ → C → ℂ} (a : δ (germFilter 𝒰 fun _ => ζ) = 0) (b : ∀ c, δ (germFilter 𝒰 (u · c)) = 0 ∧ δ (germFilter 𝒰 (u · c))⁻¹ = 0)
    (c : ∀ c, δ (germFilter 𝒰 (p · c)) = 0) (d : ∀ c, (fun s m => q s m c) ∈ subringInProof_7 δ) (i) :
    (fun s m => mvPowerSeriesDegree ζ (u m) (p m) (q s m) i) ∈ subringInProof_7 δ := by
  rcases i with _ | ⟨i, e⟩
  · exact (inrEqZero a :)
  · fin_cases i
    exacts [(inrEqZero (b e).1 :), (inrEqZero (a := (u · e)⁻¹) (b e).2 :), (inrEqZero (c e) :), d e]

variable {S : UltrafilterNumberFieldPosGermData} [Fintype X]
structure SubmoduleParSubalgebraMatrixBindData (D : CardSubMembershipCondition S (Ox r) (toLexInProof g M) X) (T : ℕ → Pt (g + r)) (𝒟 : toLexInProof g M → toLexInProof g M → toLexInProof g M → MvPolynomialMulIdentityCondition g M) : Prop where
  mem : ∀ m, T m ∈ detEqUniv g r
  ne : ∀ m o, OptimalSubvarieties.co M (T m) (o, D.c₀ o) ≠ 0
  x : ∀ o c m, (D.x o c m : ℂ) = genIdentity D.c₀ D.e (T m) (.inl (o, c))
  l : ∀ χ m, (D.l χ m : ℂ) = genIdentity D.c₀ D.e (T m) (.inr χ)
  sum : ∀ χ, ∑ o, D.e χ o = 0
  ζ : ∀ m, (D.ζ m : ℂ) = mvPolynomialInProof_7 M
  u : ∀ c m, (D.u c m : ℂ) = matrixIdentity_3 M (D.c₀ none) (rankLeMinpoly (T m)) c
  A : ∀ m o w b, derivLogDeriv M (rankLeMinpoly (T m)) (D.c₀ none) 0 w b = ∑ c, D.A o b c m * derivLogDeriv M (rankLeMinpoly (T m)) (D.c₀ o) (valueNonpos (T m) o) w c
  jt : ∀ m, mvPolynomialWittVector_2 (rankLeMinpoly (T m)) (D.c₀ none) 𝒟 D.W
  coeffEqSupport : toFunInvFun_3 S D.ζ ∈ D.k₀ ∧ ∀ c, toFunInvFun_3 S (D.u c) ∈ D.k₀
def submoduleInProof_49 {D : CardSubMembershipCondition S (Ox r) (toLexInProof g M) X} (T : ℕ → Pt (g + r)) (δ : D.PolynomialIdentityCondition) (Δ : ℕ → Pt (g + r)) : Prop :=
  (∀ m, (Δ m).IsSymm ∧ rankLeMinpoly (Δ m) = 0) ∧ ∀ j j' : elimAddCases g r M, (∀ m, OptimalSubvarieties.co M (T m) j' ≠ 0) →
    (fun s m => OptimalSubvarieties.co M (constantCoeffEqAlgebraMap (T m) (Δ m) 0 s) j / OptimalSubvarieties.co M (constantCoeffEqAlgebraMap (T m) (Δ m) 0 s) j') ∈ subringInProof_7 δ
def UltrafilterDerivationCondition_3 (g M : ℕ) : Prop := ∀ r (𝒰 : Ultrafilter ℕ) (T : ℕ → Pt (g + r)) (finiteIndexInProof_24 : ℕ → elimAddCases g r M × elimAddCases g r M → ℂ)
  (δ : Derivation ℤ (Germ (𝒰 : Filter ℕ) ℂ) (Germ (𝒰 : Filter ℕ) ℂ)), (∀ m, T m ∈ detEqUniv g r) →
  (∀ j, δ (fun m => rtImpl (OptimalSubvarieties.co M (T m)) j : ℕ → ℂ) = (fun m => finiteIndexInProof_24 m j : ℕ → ℂ)) →
  (∀ c c' m, finiteIndexInProof_24 m ((none, c), (none, c')) = 0) → ∀ᶠ m in (𝒰 : Filter ℕ), ∃ Δ : Pt (g + r), Δ.IsSymm ∧ rankLeMinpoly Δ = 0 ∧
    ∀ j, OptimalSubvarieties.co M (T m) j.2 ≠ 0 → HasDerivAt (fun s : ℂ => rtImpl (OptimalSubvarieties.co M (T m + s • Δ)) j) (finiteIndexInProof_24 m j) 0
theorem aevalIdentityIdentity_6 {z : dEqAdd S} {f : ℕ → ℂ} (h : ∀ m, (z m : ℂ) = f m) : toFunInvFun_3 S z = germFilter S.𝒰 f := congrArg (germFilter S.𝒰) (funext h)
def pImpl (M : ℕ) (T Δ : Pt (g + r)) (c : toLexInProof g M) (o : Ox r) (a s : ℂ) : ℂ :=
  MatrixPosDefCondition M (rankLeMinpoly T) c (valueNonpos T o) (valueNonpos Δ o) s + 2 * Real.pi * I * (oneIdentity_25 Δ o + 2 * s * a)
theorem hasDerivAtGtMul_3 {T Δ : Pt (g + r)} {S : Pt r} (hT : T ∈ detEqUniv g r) (hΔ : Δ.IsSymm ∧ rankLeMinpoly Δ = 0) (hS : S.IsSymm) {s : ℂ}
    {o : Ox r} {c : toLexInProof g M} (h : tendstoGtAtTop_2 M (rankLeMinpoly T) c (valueNonpos T o + s • valueNonpos Δ o) ≠ 0) :
    HasDerivAt (fun s => OptimalSubvarieties.co M (constantCoeffEqAlgebraMap T Δ S s) (o, c)) (OptimalSubvarieties.co M (constantCoeffEqAlgebraMap T Δ S s) (o, c) * pImpl M T Δ c o (atTopElim S o) s) s := by
  simp only [fun s => (differentiableOnGtBall (M := M) hT hΔ.1 hΔ.2 hS s).2]
  exact hasDerivAtGtPow hT.2 _ _ h _ _ _
theorem valueNonposIdentity {T Δ : Pt (g + r)} {S : Pt r} (hT : T ∈ detEqUniv g r) (hΔ : Δ.IsSymm ∧ rankLeMinpoly Δ = 0) (hS : S.IsSymm) (s : ℂ)
    (o : Ox r) (c c' : toLexInProof g M) : OptimalSubvarieties.co M (constantCoeffEqAlgebraMap T Δ S s) (o, c) / OptimalSubvarieties.co M (constantCoeffEqAlgebraMap T Δ S s) (o, c') =
      tendstoGtAtTop_2 M (rankLeMinpoly T) c (valueNonpos T o + s • valueNonpos Δ o) / tendstoGtAtTop_2 M (rankLeMinpoly T) c' (valueNonpos T o + s • valueNonpos Δ o) := by
  rw [(differentiableOnGtBall hT hΔ.1 hΔ.2 hS s).2, (differentiableOnGtBall hT hΔ.1 hΔ.2 hS s).2, mul_div_mul_right _ _ (ThetaGaloisAction.valueNeZero _)]

namespace SubmoduleParSubalgebraMatrixBindData
variable {D : CardSubMembershipCondition S (Ox r) (toLexInProof g M) X} {T : ℕ → Pt (g + r)} {𝒟 : toLexInProof g M → toLexInProof g M → toLexInProof g M → MvPolynomialMulIdentityCondition g M} (L : SubmoduleParSubalgebraMatrixBindData D T 𝒟)
include L
theorem valueNonposIff {m o} {c : toLexInProof g M} : tendstoGtAtTop_2 M (rankLeMinpoly (T m)) c (valueNonpos (T m) o) ≠ 0 ↔ OptimalSubvarieties.co M (T m) (o, c) ≠ 0 := by
  rw [addIdentity_11 (L.mem m).1, mul_ne_zero_iff_right (ThetaGaloisAction.valueNeZero _)]
theorem algebraMapDistinct_6 {m o} {c : toLexInProof g M} : D.x o c m ≠ 0 ↔ OptimalSubvarieties.co M (T m) (o, c) ≠ 0 := by
  rw [← div_ne_zero_iff.trans (and_iff_left (L.ne m o)), ← show _ = _ / _ from L.x o c m]
  exact ZeroMemClass.coe_eq_zero.not.symm
theorem elimCard_2 (o c c' m) : ((D.x o c' m / D.x o c m : S.k m) : ℂ) = OptimalSubvarieties.co M (T m) (o, c') / OptimalSubvarieties.co M (T m) (o, c) :=
  (map_div₀ (algebraMap (S.k m) ℂ) _ _).trans
    ((congrArg₂ (· / ·) (L.x o c' m) (L.x o c m)).trans (div_div_div_cancel_right₀ (L.ne m o) _ _))
theorem valueNonposIdentity_2 (o c c' m) : ((D.x o c' m / D.x o c m : S.k m) : ℂ) =
    tendstoGtAtTop_2 M (rankLeMinpoly (T m)) c' (valueNonpos (T m) o) / tendstoGtAtTop_2 M (rankLeMinpoly (T m)) c (valueNonpos (T m) o) := by
  rw [L.elimCard_2, addIdentity_11 (L.mem m).1, addIdentity_11 (L.mem m).1, mul_div_mul_right _ _ (ThetaGaloisAction.valueNeZero _)]
theorem ackMembership (o) : D.x o (D.c₀ o) = 1 := funext fun m => Subtype.ext ((L.x o _ m).trans (div_self (L.ne m o)))
theorem oneBound_62 (o c) : D.x o c / D.x o (D.c₀ o) = D.x o c := by rw [L.ackMembership, div_one]
theorem degreeEqValuation (tan : UltrafilterDerivationCondition_3 g M) (δ : D.PolynomialIdentityCondition) : ∃ Δ, submoduleInProof_49 T δ Δ := by
  have h1 : ∀ j : elimAddCases g r M × elimAddCases g r M, ∃ d : ℕ → ℂ, δ (germFilter S.𝒰 fun m => rtImpl (OptimalSubvarieties.co M (T m)) j) = germFilter S.𝒰 d ∧
      (j.1.1 = none → j.2.1 = none → d = 0) := fun j => by
    by_cases h : j.1.1 = none ∧ j.2.1 = none
    · obtain ⟨⟨o, c⟩, o', c'⟩ := j
      obtain ⟨rfl, rfl⟩ : o = none ∧ o' = none := h
      refine ⟨0, (CardSubMembershipCondition.toSubringInProof δ ?_).trans (map_zero _).symm, fun _ _ => rfl⟩
      rw [← aevalIdentityIdentity_6 (z := D.u c / D.u c') fun m => ?_, divEqMulInvMapMulEq]
      · exact div_mem (L.coeffEqSupport.2 c) (L.coeffEqSupport.2 c')
      · have := L.ne m none
        rw [rtImpl, spanBoundIdentity (L.mem m).1, spanBoundIdentity (L.mem m).1]
        rw [spanBoundIdentity (L.mem m).1] at this
        exact (map_div₀ (algebraMap (S.k m) ℂ) _ _).trans
          ((congrArg₂ (· / ·) (L.u c m) (L.u c' m)).trans (div_div_div_cancel_right₀ this _ _))
    · obtain ⟨d, hd⟩ := Quot.exists_rep (δ (germFilter S.𝒰 fun m => rtImpl (OptimalSubvarieties.co M (T m)) j))
      exact ⟨d, hd.symm, fun a b => absurd ⟨a, b⟩ h⟩
  choose d h1 h2 using h1
  obtain ⟨Δ, a, b⟩ := existsFilter_4 (P := fun Δ : Pt (g + r) => Δ.IsSymm ∧ rankLeMinpoly Δ = 0)
    ((tan r S.𝒰 T (fun m j => d j m) (δ.restrictScalars ℤ) L.mem h1 fun c c' m => congrFun (h2 _ rfl rfl) m).mono
      fun m ⟨Δ, p, q, t⟩ => ⟨Δ, ⟨p, q⟩, t⟩)
  refine ⟨Δ, a, fun j j' hj => ⟨d (j, j'), ?_, b.mono fun m hm => ?_⟩⟩
  · simp only [tIdentity]
    exact h1 (j, j')
  · simp only [addIdentity_332]
    exact hm (j, j') (hj m)
variable {δ : D.PolynomialIdentityCondition} {Δ : ℕ → Pt (g + r)} (G : submoduleInProof_49 T δ Δ)
include G
theorem valueNonposMemSubring (o) {c₁ : toLexInProof g M} (h : ∀ m, OptimalSubvarieties.co M (T m) (o, c₁) ≠ 0) (c) : (fun s m =>
    tendstoGtAtTop_2 M (rankLeMinpoly (T m)) c (valueNonpos (T m) o + s • valueNonpos (Δ m) o) / tendstoGtAtTop_2 M (rankLeMinpoly (T m)) c₁ (valueNonpos (T m) o + s • valueNonpos (Δ m) o)) ∈ subringInProof_7 δ := by
  simpa only [fun m => valueNonposIdentity (M := M) (L.mem m) (G.1 m) isSymm_zero] using G.2 (o, c) (o, c₁) h
theorem diagonalEqSubmoduleZMod (o) {c₁ : toLexInProof g M} (h : ∀ m, OptimalSubvarieties.co M (T m) (o, c₁) ≠ 0) (c) : δ (toFunInvFun_3 S (D.x o c / D.x o c₁)) =
    germFilter S.𝒰 fun m => derivLogDeriv M (rankLeMinpoly (T m)) c₁ (valueNonpos (T m) o) (valueNonpos (Δ m) o) c := by
  have := germFilterIdentity (L.valueNonposMemSubring G o h c) (.of_forall fun m => hasDerivAtGtAdd (L.mem m).2 _ _ (s := 0)
    (by rw [zero_smul, add_zero]; exact L.valueNonposIff.2 (h m)) c)
  simp only [zero_smul, add_zero] at this
  exact (congrArg δ (aevalIdentityIdentity_6 (L.valueNonposIdentity_2 o c₁ c))).trans this
theorem germFilterIdentity_9 (o c) : δ (toFunInvFun_3 S (D.x o c)) = germFilter S.𝒰 fun m => derivLogDeriv M (rankLeMinpoly (T m)) (D.c₀ o) (valueNonpos (T m) o) (valueNonpos (Δ m) o) c := by
  rw [← L.diagonalEqSubmoduleZMod G o (L.ne · o), L.oneBound_62]
theorem subringIdentity (o b) : D.submoduleInProof δ o b = germFilter S.𝒰 fun m => derivLogDeriv M (rankLeMinpoly (T m)) (D.c₀ none) 0 (valueNonpos (Δ m) o) b := by
  simp only [CardSubMembershipCondition.submoduleInProof, L.germFilterIdentity_9 G, fun m => L.A m o]
  exact (germFilterIdentity_6 (fun c m => (D.A o b c m : ℂ)) _).symm
theorem mvPolynomialInProof_42 (o) {c : toLexInProof g M} (h : ∀ m, OptimalSubvarieties.co M (T m) (o, c) ≠ 0) : D.submoduleInProof_105 δ o c = germFilter S.𝒰 fun m =>
    hasDerivAtGtEval M (rankLeMinpoly (T m)) c (valueNonpos (T m) o) (valueNonpos (Δ m) o) - hasDerivAtGtEval M (rankLeMinpoly (T m)) (D.c₀ none) 0 (valueNonpos (Δ m) o) := by
  rw [funext fun m => (L.jt m c _ (valueNonpos (Δ m) o) (L.valueNonposIff.2 (h m))).2, germFilterEqAeval_2, CardSubMembershipCondition.submoduleInProof_105, aevalIdentityIdentity_6 L.ζ, funext (L.subringIdentity G o),
    funext fun e => aevalIdentityIdentity_6 (L.u e), funext fun e => aevalIdentityIdentity_6 (z := D.x o e / D.x o c) (L.valueNonposIdentity_2 o c e)]
theorem j1Impl (o c) : δ (toFunInvFun_3 S (D.x o c)) = ∑ b, aeval (mvPowerSeriesDegree (toFunInvFun_3 S D.ζ) (fun e => toFunInvFun_3 S (D.u e)) (fun _ => 0)
    fun e => toFunInvFun_3 S (D.x o e)) (𝒟 (D.c₀ o) c b) * D.submoduleInProof δ o b := by
  rw [L.germFilterIdentity_9 G, funext fun m => (L.jt m _ _ (valueNonpos (Δ m) o) (L.valueNonposIff.2 (L.ne m o))).1 c, germFilterIdentity_6]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [germFilterEqAeval_2, L.subringIdentity G, aevalIdentityIdentity_6 L.ζ, funext fun e => aevalIdentityIdentity_6 (L.u e),
    funext fun e => (congrArg (toFunInvFun_3 S) (L.oneBound_62 o e)).symm.trans (aevalIdentityIdentity_6 (L.valueNonposIdentity_2 o _ e))]
  rfl
theorem mvPolynomialMemSubring_2 (o) (p : ℕ → toLexInProof g M → ℂ) (hp : ∀ c, δ (germFilter S.𝒰 (p · c)) = 0) (i) : (fun s m =>
    mvPowerSeriesDegree (mvPolynomialInProof_7 M) (matrixIdentity_3 M (D.c₀ none) (rankLeMinpoly (T m))) (p m) (fun e => tendstoGtAtTop_2 M (rankLeMinpoly (T m)) e (valueNonpos (T m) o + s • valueNonpos (Δ m) o) /
      tendstoGtAtTop_2 M (rankLeMinpoly (T m)) (D.c₀ o) (valueNonpos (T m) o + s • valueNonpos (Δ m) o)) i) ∈ subringInProof_7 δ := by
  have a : germFilter S.𝒰 (fun _ => mvPolynomialInProof_7 M) ∈ D.k₀ := by rw [← aevalIdentityIdentity_6 L.ζ]; exact L.coeffEqSupport.1
  have b : ∀ e, germFilter S.𝒰 (fun m => matrixIdentity_3 M (D.c₀ none) (rankLeMinpoly (T m)) e) ∈ D.k₀ := fun e => by
    rw [← aevalIdentityIdentity_6 (L.u e)]; exact L.coeffEqSupport.2 e
  exact subringMembership_107 (CardSubMembershipCondition.toSubringInProof δ a) (fun e => ⟨CardSubMembershipCondition.toSubringInProof δ (b e), CardSubMembershipCondition.toSubringInProof δ (inv_mem (b e))⟩) hp (L.valueNonposMemSubring G o (L.ne · o)) i
theorem j2Impl (h0 : ∀ o b, δ (D.submoduleInProof δ o b) = 0) (o) {c : toLexInProof g M} (h : ∀ m, OptimalSubvarieties.co M (T m) (o, c) ≠ 0) :
    δ (D.matrixIdentity_10 δ (D.x o c)) = D.submoduleInProof_105 δ o c - D.submoduleInProof_105 δ o (D.c₀ o) := by
  have t := mul_mem (L.valueNonposMemSubring G o h (D.c₀ o)) (sum_mem (t := Finset.univ) fun b _ => mul_mem
    (aevalMemSubring_2 (L.mvPolynomialMemSubring_2 G o 0 fun _ => map_zero δ) (𝒟 (D.c₀ o) c b)) (inrEqZero (L.subringIdentity G o b ▸ h0 o b)))
  have z : ∀ m {c : toLexInProof g M}, OptimalSubvarieties.co M (T m) (o, c) ≠ 0 → tendstoGtAtTop_2 M (rankLeMinpoly (T m)) c (valueNonpos (T m) o + (0 : ℂ) • valueNonpos (Δ m) o) ≠ 0 :=
    fun m c h => by rw [zero_smul, add_zero]; exact L.valueNonposIff.2 h
  have := germFilterIdentity t (.of_forall fun m => ((hasDerivAtInProof_2 (L.mem m).2 _ _ (z m (h m))).sub
    (hasDerivAtInProof_2 (L.mem m).2 _ _ (z m (L.ne m o)))).congr_of_eventuallyEq (by
      filter_upwards [valueNeZero_13 (L.mem m).2 _ (valueNonpos (Δ m) o) (L.valueNonposIff.2 (h m)),
        valueNeZero_13 (L.mem m).2 _ (valueNonpos (Δ m) o) (L.valueNonposIff.2 (L.ne m o))] with s a b
      refine Eq.trans ?_ (addEqSub_2 (L.mem m).2 _ _ b a)
      simp only [Pi.mul_apply, Finset.sum_apply, inv_div]
      exact congrArg (_ * ·) ((L.jt m _ _ _ b).1 c).symm))
  rw [L.mvPolynomialInProof_42 G o h, L.mvPolynomialInProof_42 G o (L.ne · o), ← map_sub, CardSubMembershipCondition.matrixIdentity_10, L.germFilterIdentity_9 G, ← L.oneBound_62 o c,
    aevalIdentityIdentity_6 (z := D.x o c / D.x o (D.c₀ o)) (L.valueNonposIdentity_2 o _ c), ← germFilterIdentity_7, ← map_mul]
  refine (congrArg δ (congrArg _ (funext fun m => ?_))).trans (this.trans (congrArg _ (funext fun m => ?_)))
  · simp only [Pi.mul_apply, Finset.sum_apply, Pi.inv_apply, inv_div, zero_smul, add_zero]
    exact congrArg (_ * ·) ((L.jt m _ _ _ (L.valueNonposIff.2 (L.ne m o))).1 c)
  · simp only [Pi.sub_apply, zero_smul, add_zero]
    exact (sub_sub_sub_cancel_right _ _ _).symm
theorem matrixIdentity_10 (χ) : D.matrixIdentity_10 δ (D.l χ) = ∑ o, D.e χ o * germFilter S.𝒰 fun m =>
    pImpl M (T m) (Δ m) (D.c₀ o) o 0 0 - pImpl M (T m) (Δ m) (D.c₀ none) none 0 0 := by
  have e : toFunInvFun_3 S (D.l χ) = 1 * ∏ o, germFilter S.𝒰
      (fun m => OptimalSubvarieties.co M (T m) (o, D.c₀ o) / OptimalSubvarieties.co M (T m) (none, D.c₀ none)) ^ D.e χ o := by
    simp only [one_mul, ← germFilterIdentity_8, ← map_prod]
    exact aevalIdentityIdentity_6 fun m => (L.l χ m).trans ((prodIdentity_36 _ _ (L.sum χ) (L.ne m none)).symm.trans (by rw [Finset.prod_apply]; rfl))
  have n : ∀ o, germFilter S.𝒰 (fun m => OptimalSubvarieties.co M (T m) (o, D.c₀ o) / OptimalSubvarieties.co M (T m) (none, D.c₀ none)) ≠ 0 := fun o =>
    germFilterNeZero fun m => div_ne_zero (L.ne m o) (L.ne m none)
  rw [CardSubMembershipCondition.matrixIdentity_10, e, coeffIdentity_2 δ _ _ _ n one_ne_zero, δ.map_one_eq_zero, mul_zero, zero_add]
  refine Finset.sum_congr rfl fun o _ => congrArg (_ * ·) ?_
  have a : ∀ m o, HasDerivAt (fun s => OptimalSubvarieties.co M (constantCoeffEqAlgebraMap (T m) (Δ m) 0 s) (o, D.c₀ o)) _ 0 := fun m o =>
    hasDerivAtGtMul_3 (L.mem m) (G.1 m) isSymm_zero (by rw [zero_smul, add_zero]; exact L.valueNonposIff.2 (L.ne m o))
  have := germFilterIdentity (G.2 (o, D.c₀ o) (none, D.c₀ none) (L.ne · none))
    (.of_forall fun m => (a m o).div (a m none) (by rw [tIdentity]; exact L.ne m none))
  simp only [tIdentity] at this
  rw [this, inv_mul_eq_iff_eq_mul₀ (n o), ← map_mul]
  refine congrArg _ (funext fun m => ?_)
  have := L.ne m none
  simp only [Pi.mul_apply, pImpl, mul_zero, zero_mul]
  field_simp
end SubmoduleParSubalgebraMatrixBindData

end OptimalSubvarieties.ThetaGaloisOrbits.AffineHeightSubfieldCondition
