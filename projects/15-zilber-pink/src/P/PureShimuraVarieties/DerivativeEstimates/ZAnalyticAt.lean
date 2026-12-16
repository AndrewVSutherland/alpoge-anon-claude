import P.SiegelModularVarieties.AnalyticZeroLoci.MulCommLinearMap

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace PureShimura.InvariantKernel.onePoint_31
open Matrix Complex Filter Topology Metric PureShimura.L PureShimura.AutomorphicForms.Y PureShimura.Z.submonoidCondition
open PureShimura.N (IsUnitCondition ComapIdentitySubmoduleCondition)
open PureShimura.N.AddEqOfEqSubTransposePowTheory (submonoidInProof_3 ElimSubmonoidCondition subalgebraInProof_14 mulAssocMulNonsingInvCancelLeft mulEqLie subalgebraIffAnalyticAt)
open PureShimura.AutomorphicForms (adjoinEqA BasisAevalIdentityCondition idealInProof cardEqT)
open PureShimura.AutomorphicForms.P (mvPolynomialEqSum mulEqArithmeticAction)
open PureShimura.MonodromyFramework (MatrixIsOpenConvexIsConnectedData)
variable {D : Dt} {ψ : MatrixMvPolynomialCondition D.n ℝ → ℂ} {k : ℕ} {x : MatrixMvPolynomialCondition D.n ℝ} {Z Z' n : MatrixMvPolynomialCondition D.n ℂ} {P c S : ℝ} {𝒲 : Submodule ℂ (MatrixMvPolynomialCondition D.n ℂ)}

variable (ψ k x Z) in
def val : ℂ := ψ (epsilonEpsilonSpec x (D.e2 Z)) / D.castGt (D.e2 Z) x ^ k
variable (x Z) in
def SubringLamCondition : Prop := ∃ y, ComapIdentitySubmoduleCondition D (D.e2 Z) x y
variable (𝒲) in
def Ab : Prop := ∀ Z ∈ 𝒲, ∀ Z' ∈ 𝒲, ad D.L ℂ Z * ad D.L ℂ Z' = ad D.L ℂ Z' * ad D.L ℂ Z ∧
  ∀ Z'' ∈ 𝒲, ad D.L ℂ Z * ad D.L ℂ Z' * ad D.L ℂ Z'' = 0
theorem Ab.subgroupEquiv_2 (h : Ab 𝒲) (m : Z ∈ 𝒲) : IsUnitCondition D (D.e2 Z) := (comapIdentityConnectedComponentIn D).1 _ ((pow_three' _).trans ((h Z m Z m).2 Z m))
theorem Ab.add (h : Ab 𝒲) (m : Z ∈ 𝒲) (m' : Z' ∈ 𝒲) : D.e2 (Z + Z') = D.e2 Z * D.e2 Z' := by
  have h1 := (h Z m Z m).2 Z' m'
  have h2 := (h Z m Z' m').2 Z' m'
  have h3 := (h Z' m' Z m).1
  rw [Dt.e2, Dt.e2, Dt.e2, addIdentity_2]
  generalize ad D.L ℂ Z = A at h1 h2 h3 ⊢
  generalize ad D.L ℂ Z' = B at h1 h2 h3 ⊢
  simp only [sq, mul_add, add_mul, one_mul, mul_one, smul_mul_assoc, mul_smul_comm, ← mul_assoc, h1, h2, h3, zero_mul, smul_zero]
  module
theorem valuationBound_17 (hx : x ∈ D.X) : SubringLamCondition x 0 := ⟨x, by rw [oneIdentity_12]; exact N.AddEqOfEqSubTransposePowTheory.grindInProof hx⟩
variable (ψ k P c n) in
structure OnePointSignIdentityDistAbsData : Prop where
  ok : ∀ x ∈ D.X, ∀ ζ : ℂ, 0 ≤ ζ.im → SubringLamCondition x (ζ • n)
  mapsToIdentity : ∀ x ∈ D.X, ∀ m : ℤ, val ψ k x (((P * m : ℝ) : ℂ) • n) = ψ x
  valuationBound : ∀ x ∈ D.X, ∀ S, (∀ s : ℝ, ‖val ψ k x ((s : ℂ) • n)‖ ≤ S) → ∀ t : ℝ, 0 ≤ t → ‖val ψ k x ((I * t) • n)‖ ≤ Real.exp (c * t) * S
theorem OnePointSignIdentityDistAbsData.mono (d : OnePointSignIdentityDistAbsData ψ k n P c) {c' : ℝ} (l : c ≤ c') : OnePointSignIdentityDistAbsData ψ k n P c' := ⟨d.ok, d.mapsToIdentity, fun x hx S h t t0 =>
  (d.valuationBound x hx S h t t0).trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right l t0))
    ((norm_nonneg _).trans (h 0)))⟩
theorem valuationBound_10 (t : ℝ) : (I * t).im = t := by rw [I_mul_im, ofReal_re]
variable (cn : BasisAevalIdentityCondition)
include cn
theorem castGtDistinct (h : Ab 𝒲) (hx : x ∈ D.X) (m : Z ∈ 𝒲) (m' : Z' ∈ 𝒲) (o : SubringLamCondition x Z) (o' : SubringLamCondition (epsilonEpsilonSpec x (D.e2 Z)) Z') :
    SubringLamCondition x (Z' + Z) ∧ val ψ k x (Z' + Z) = val ψ k (epsilonEpsilonSpec x (D.e2 Z)) Z' / D.castGt (D.e2 Z) x ^ k := by
  have t := (mulIdentity_6 comapIdentityConnectedComponentIn hx (h.subgroupEquiv_2 m) (epsilonSpecOfReal o) (h.subgroupEquiv_2 m')).1 (epsilonSpecOfReal o')
  exact ⟨⟨_, by rw [h.add m' m]; exact t⟩, by rw [val, val, h.add m' m, trdegIdentity comapIdentityConnectedComponentIn hx (mulAssocMulNonsingInvCancelLeft (h.subgroupEquiv_2 m') (h.subgroupEquiv_2 m)) t,
    ((cn D).1 _ (h.subgroupEquiv_2 m) x hx _ (epsilonSpecOfReal o)).2.1, mul_pow, div_div]⟩
theorem valuationIdentity_10 {γ : memPts D.n} (g : ArithmeticActionCondition_2 D.L D.y₀ γ) (l : ∀ y ∈ D.X, ψ (arithmeticAction γ y) = D.castGt (adjoinEqA D γ) y ^ k * ψ y) (hx : x ∈ D.X)
    (posOfNeZero : IsUnitCondition D (D.e2 Z)) (o : SubringLamCondition x Z) : SubringLamCondition (arithmeticAction γ x) (adjoinEqA D γ *ᵥ Z) ∧
      val ψ k (arithmeticAction γ x) (adjoinEqA D γ *ᵥ Z) = val ψ k x Z * D.castGt (adjoinEqA D γ) x ^ k := by
  have auImpl := comapIdentityConnectedComponentIn
  have a := mulEqArithmeticAction g
  have e0 := mulIdentity_309 a.1 (mul_nonsing_inv _ a.1.1) Z
  have aG : IsUnitCondition D (D.e2 (adjoinEqA D γ *ᵥ Z)) := by rw [e0]; exact mulAssocMulNonsingInvCancelLeft a.1 (mulAssocMulNonsingInvCancelLeft posOfNeZero (mulEqLie a.1 (mul_nonsing_inv _ a.1.1)))
  have e1 : D.e2 (adjoinEqA D γ *ᵥ Z) * adjoinEqA D γ = adjoinEqA D γ * D.e2 Z := by rw [e0, mul_assoc, mul_assoc, nonsing_inv_mul _ a.1.1, mul_one]
  have t := epsilonSpecOfReal o
  have s := a.2.2 x hx
  have t2 := (mulIdentity_6 auImpl hx a.1 s aG).2 (by rw [e1]; exact (mulIdentity_6 auImpl hx posOfNeZero t a.1).1 (a.2.2 _ t.1) :
    ComapIdentitySubmoduleCondition D _ x (arithmeticAction γ (epsilonEpsilonSpec x (D.e2 Z))))
  have j2Impl := (cn D).1 _ posOfNeZero x hx _ t
  have e := congrArg (· ^ k) ((((cn D).1 _ a.1 x hx _ s).2.1 _).symm.trans ((congrArg (D.castGt · x) e1).trans (j2Impl.2.1 _)))
  simp only [mul_pow] at e
  refine ⟨⟨_, t2⟩, ?_⟩
  rw [val, val, trdegIdentity auImpl s.1 aG t2, l _ t.1, div_mul_eq_mul_div, div_eq_div_iff (pow_ne_zero _ ((cn D).1 _ aG _ s.1 _ t2).1)
    (pow_ne_zero _ j2Impl.1)]
  linear_combination (-ψ (epsilonEpsilonSpec x (D.e2 Z))) * e
theorem OnePointSignIdentityDistAbsData.conj (d : OnePointSignIdentityDistAbsData ψ k n P c) (h : Ab 𝒲) (m : n ∈ 𝒲) {γ : memPts D.n} (g : ArithmeticActionCondition_2 D.L D.y₀ γ)
    (l : ∀ y ∈ D.X, ψ (arithmeticAction γ y) = D.castGt (adjoinEqA D γ) y ^ k * ψ y) : OnePointSignIdentityDistAbsData ψ k (adjoinEqA D γ *ᵥ n) P c := by
  have q := fun x hx (ζ : ℂ) z => valuationIdentity_10 cn g l hx (h.subgroupEquiv_2 (𝒲.smul_mem ζ m)) (d.ok x hx ζ z)
  simp only [mulVec_smul] at q
  refine ⟨fun y hy => ?_, fun y hy => ?_, fun y hy => ?_⟩ <;> obtain ⟨x, hx, rfl⟩ := g.2.ge hy
  · exact fun ζ z => (q x hx ζ z).1
  · exact fun m => by rw [(q x hx _ (ofReal_im _).ge).2, d.mapsToIdentity x hx, l x hx, mul_comm]
  intro S b t t0
  have j := norm_pos_iff.2 (pow_ne_zero k ((cn D).1 _ (mulEqArithmeticAction g).1 x hx _ ((mulEqArithmeticAction g).2.2 x hx)).1)
  rw [(q x hx _ (t0.trans_eq (valuationBound_10 t).symm)).2, norm_mul, ← le_div_iff₀ j, mul_div_assoc]
  exact d.valuationBound x hx _ (fun s => (le_div_iff₀ j).2 (by rw [← norm_mul, ← (q x hx _ (ofReal_im _).ge).2]; exact b s)) t t0
theorem analyticAtInProof_22 (hψ : D.OpensDifferentiableAtToMulData ψ) (c : MatrixIsOpenConvexIsConnectedData D) {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E] {F : E → MatrixMvPolynomialCondition D.n ℂ}
    {p : E} (analyticAtGtPolynomial : AnalyticAt ℂ F p) (ga : ∀ q, IsUnitCondition D (D.e2 (F q))) {v : Fin c.N → ℂ} (hvImpl : v ∈ c.Ω) (o : SubringLamCondition (c.pt v) (F p)) :
    AnalyticAt ℂ (fun q : E × (Fin c.N → ℂ) => val ψ k (c.pt q.2) (F q.1)) (p, v) := by
  have auImpl := comapIdentityConnectedComponentIn
  have polynomialInProof : ∀ u, IsUnitCondition D (D.e2 (c.B *ᵥ u)) := fun u => (auImpl D).1 _ (((auImpl D).2.2 _ mvPolynomialEqSum).2.1 _ (by rw [mulVec_mulVec, c.op.2.2.2.2]))
  have prodEqZero : ∀ q : E × (Fin c.N → ℂ), q.2 ∈ c.Ω → ∀ y, ComapIdentitySubmoduleCondition D (D.e2 (F q.1)) (c.pt q.2) y ↔
      ComapIdentitySubmoduleCondition D (D.e2 (F q.1) * D.e2 (c.B *ᵥ q.2)) D.y₀ y := fun q hu y => by
    have tr := (((continuousContinuous D).1 _ mvPolynomialEqSum).2 _ (c.bij.1 _ hu).1).2.1
    rw [MonodromyFramework.AnalyticOnNhdCongrExistsGtTheory.submatrixEqMatrix c hu] at tr
    exact mulIdentity_6 auImpl mvPolynomialEqSum (polynomialInProof _) tr (ga _)
  have aG : submonoidInProof_3 (subalgebraInProof_14 (p, v)) fun q : E × (Fin c.N → ℂ) => D.e2 (F q.1) * D.e2 (c.B *ᵥ q.2) :=
    (ElimSubmonoidCondition.e2 (subalgebraIffAnalyticAt.2 (AnalyticAt.comp (f := Prod.fst) (x := (p, v)) analyticAtGtPolynomial analyticAt_fst))).mul
      (ElimSubmonoidCondition.e2 (subalgebraIffAnalyticAt.2 (AnalyticAt.comp (f := Prod.snd) (x := (p, v)) (MonodromyFramework.IsBoundedPreimageDifferentiableAtTheory.natDegreeNeEval c.B.mulVecLin v) analyticAt_snd)))
  have t := (prodEqZero (p, v) hvImpl _).1 (epsilonSpecOfReal o)
  obtain ⟨m1, -, prodEqMul⟩ := matrixEqExp auImpl rangeLeStar mvPolynomialEqSum aG (fun q => mulAssocMulNonsingInvCancelLeft (ga _) (polynomialInProof _)) t
  refine ((analyticAtGt hψ (m1.mono fun q h => h.1) prodEqMul).div (AnalyticAt.pow (castGtMembership_2 aG D.y₀) k)
    (pow_ne_zero _ ((cn D).1 _ (mulAssocMulNonsingInvCancelLeft (ga _) (polynomialInProof _)) _ mvPolynomialEqSum _ t).1)).congr ?_
  filter_upwards [m1, (continuous_snd.tendsto (p, v)).eventually (c.op.1.eventually_mem hvImpl)] with q a b
  rw [val, trdegIdentity auImpl (c.bij.1 _ b).1 (ga _) ((prodEqZero q b _).2 a), castGtEqDet _ (c.pt q.2), MonodromyFramework.AnalyticOnNhdCongrExistsGtTheory.submatrixEqMatrix c b]
  rfl

end PureShimura.InvariantKernel.onePoint_31
