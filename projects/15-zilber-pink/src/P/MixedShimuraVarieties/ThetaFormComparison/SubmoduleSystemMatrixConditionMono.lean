import P.MixedShimuraVarieties.ThetaFormComparison.LawProj
import P.MixedShimuraVarieties.CutOutByForms.SubmoduleCompletion
import P.MixedShimuraVarieties.MixedSiegelBounds.LeAddRightSelfLeFactorial

set_option autoImplicit false
noncomputable section
namespace MixedShimuraBounds.commuteInProof
open Matrix Complex PureShimura PureShimura.L MixedShimura MixedShimura.S MixedShimura.ComapIdentityIsGaloisCondition MixedShimura.SubmoduleFinAttributeCandData MvPolynomial
open OptimalSubvarieties (co ssImpl elimAddCases)
open SiegelOptimalBounds (E Le ContainsSpecialLinearImpl polynomialIdentity_2 cardLeMinpoly)
open PureShimuraBounds.B (subgroupInProof_24)
open PureShimura.AutomorphicForms (cardEqT adjoinEqA)

variable {b b' : ℕ} (l : b ≤ b')
include l
theorem LawSubgroupBaseVarCastData.mono {g r M a : ℕ} (h : LawSubgroupBaseVarCastData g r M a b) : LawSubgroupBaseVarCastData g r M a b' :=
  ⟨h.law, h.low, fun T m => (h.matrixEqFinitePlace T m).imp fun _ p => ⟨p.1.trans l, p.2⟩, fun T m => (h.differentiableOnIdentity_2 T m).imp fun _ p => ⟨p.1.trans l, p.2⟩⟩
theorem mvPowerSeries_2.mono {D κ} [Fintype κ] {t : _ → κ → ℂ} {Λ a j 𝒥} (h : mvPowerSeries_2 D t Λ a j b 𝒥) : mvPowerSeries_2 D t Λ a j b' 𝒥 :=
  ⟨h.differentiableAtGtTop, h.law, h.low, fun y m => (h.differentiableOnIdentity_2 y m).imp fun _ p => ⟨p.1.trans l, p.2⟩⟩
variable {n g r : ℕ} {D : Datum n} {μ₀ : MatrixMvPolynomialCondition n ℂ} {B : SubmoduleFinAttributeCandData g} {𝔲 : OptimalSubvarieties.Sub r}
theorem SubmoduleSystemMatrixCondition.mono {e : RankMatrixCondition D μ₀ r B 𝔲} (h : SubmoduleSystemMatrixCondition e b) : SubmoduleSystemMatrixCondition e b' := ⟨h.1.trans l, h.2.1.trans l, fun _ _ _ => PureShimuraBounds.B.logHeightBound_2 (h.2.2.1 _ _ _) l,
  fun t m A p q i => (h.2.2.2 t m A p q i).trans (mul_le_mul_of_nonneg_right (Nat.cast_le.2 l) p)⟩
theorem frameMatrixInclusion {Γ} : formsLe D μ₀ Γ b ⊆ formsLe D μ₀ Γ b' := fun _ ⟨k, p, s, f, h, q⟩ =>
  ⟨k, p.trans l, s, f, fun c m => ⟨fun i => PureShimuraBounds.B.logHeightBound_2 ((h c m).1 i) l, (h c m).2⟩, q⟩
omit l
theorem primePadicAlgCl_2 {F k R} (g : PureShimuraBounds.submoduleCompletion F) (b : ContainsSpecialLinearImpl R) (l : k ≤ 999) : E k R ≤ F R := ackBoundPowBound (m := 0) g b le_rfl l
theorem equivFinStarIdentity (b1Impl : OptimalSubvarieties.B1Impl) (matrixIdentity_5 : OptimalSubvarieties.LieCondition) : SubmoduleCompletionDynamical := by
  rintro fs sc sr up F equivFinInProof n D μ₀ h₀ g r B 𝔲 e g' m c τ q M R starIdentity_2 cs natDegreeEqQ q0 matrixInProof_82 bal valueEqZero_22 Γ lb δ _ ⟨𝒢, hG, rfl⟩
  have hAckBound : ContainsSpecialLinearImpl (R + M) := valueEqZero_22.arithmeticAllDegreesForm_3.mono le_add_self
  obtain ⟨a, p, fs⟩ := fs g M r (E 95 (R + M)) (valueEqZero_22.mono le_rfl le_self_add) ⟨SiegelOptimalBounds.stepIffWIdentityLe 95 le_add_self, cardLeMinpoly 95 (starIdentity_2.2.1.trans le_self_add)⟩
  obtain ⟨a', p', j, pj, 𝒥, sc, ms⟩ := sc n D μ₀ h₀ g r B 𝔲 e g' m c τ q M R starIdentity_2 cs natDegreeEqQ q0 matrixInProof_82 bal valueEqZero_22
  rw [SiegelOptimalBounds.addIdentity_3] at p fs
  replace up := up n D μ₀ h₀ g r B 𝔲 e M _ _ _ Γ a a' j _ 𝒥 (hAckBound.E _) p (SiegelOptimalBounds.up p') (SiegelOptimalBounds.up pj)
    ((sr n D μ₀ h₀ g r B 𝔲 e R starIdentity_2).mono (SiegelOptimalBounds.up (SiegelOptimalBounds.stepIffWIdentityLe 3 le_self_add))) fs (sc.mono (SiegelOptimalBounds.up le_rfl))
    (fun γ h => ⟨lb.1.1 γ h, let ⟨β, y, δ, δ', z, w, v⟩ := lb.2 γ h; ⟨β, y, δ, ⟨δ', z, w⟩, v⟩⟩) δ
  obtain ⟨π₁, π₂, π, -⟩ := (b1Impl g' 0).2 g r M
  have valuationBound : ∀ μ ∈ hermitianDomain D μ₀, (show SiegelModularVarieties.Pt (g' + 0) from τ (e.σ μ).2) ∈ OptimalSubvarieties.detEqUniv g' 0 := fun μ m =>
    ⟨(ms _ (mvPolynomialEqAeval e m).2.1).1, ms _ (mvPolynomialEqAeval e m).2.1⟩
  have ev : ∀ μ ∈ hermitianDomain D μ₀, ∀ P, eval (intermediateFieldIdentity (co M) (fun y => SiegelModularVarieties.spanBound M (τ y)) (e.σ μ)) (rename (fun k => (π₁ k, (π₂ k).2)) P) =
      eval (co M (mvPolynomialPolynomial_3 e τ μ)) P := fun μ m P => by
    rw [eval_rename]
    have : ∀ k : elimAddCases g' 0 M, co M (show SiegelModularVarieties.Pt (g' + 0) from τ (e.σ μ).2) k = SiegelModularVarieties.spanBound M (τ (e.σ μ).2) k.2 := by
      rintro ⟨_ | o, c⟩
      exacts [(((b1Impl g' 0).1 _ (valuationBound μ m)).2.2.2 M (none, c)).2, o.1.1.elim0]
    exact congrArg (eval · P) (funext fun k => ((π _ (mvPolynomialEqAeval e m).1 _ (valuationBound μ m) k).trans (congrArg (_ * ·) (this _))).symm)
  have le : E 2 (δ + E (1 + 95) (R + M)) ≤ F (δ + R + M) := by
    have valuationLePow := hAckBound.mono (show _ ≤ δ + R + M by omega)
    exact (SiegelOptimalBounds.stepIffWIdentityLe 2 (polynomialIdentity_2 (k := 1 + 95) valuationLePow (.add (.subInProof_2 (cardLeMinpoly _ (by omega))) (.subInProof_2 (SiegelOptimalBounds.stepIffWIdentityLe _ (by omega)))))).trans
      ((SiegelOptimalBounds.addIdentity_3 _ _ _).trans_le (primePadicAlgCl_2 equivFinInProof valuationLePow (by norm_num)))
  refine univInProof_3 (D := D.numberFieldEqOne) (fun _ => And.left) fun μ m z => ?_
  obtain ⟨P, hP, z⟩ : ∃ P ∈ 𝒢, eval (co M (mvPolynomialPolynomial_3 e τ μ)) P ≠ 0 := by
    by_contra! y
    exact z ⟨m, ((matrixIdentity_5 g r g' 0).1 _ _).1.2 ⟨(mvPolynomialEqAeval e m).1, valuationBound μ m⟩, y⟩
  obtain ⟨T, u, v⟩ := up (rename _ P) ⟨(hG P hP).1.imp fun _ y => ⟨y.1, y.2.rename_isHomogeneous⟩, fun _ => trivial⟩
  obtain ⟨f, y, w⟩ : ∃ f ∈ T, f μ ≠ 0 := by
    by_contra! y
    exact z ((ev μ m P).symm.trans (v.ge ⟨m, y⟩).2)
  exact ⟨f, frameMatrixInclusion le (u y), w, fun ν k => (v.le ⟨k.1, (ev ν k.1 P).trans (k.2.2 P hP)⟩).2 f y⟩
end MixedShimuraBounds.commuteInProof
