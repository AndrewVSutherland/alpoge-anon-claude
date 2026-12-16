import P.MixedShimuraVarieties.MixedCaseAssembly.OfAssociativeAlgebraOfAssociativeRing

set_option autoImplicit false
noncomputable section
namespace OptimalSubvarieties
open Matrix Complex SiegelModularVarieties Filter Topology
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}
open MvPolynomial Sum

variable {M : ℕ}
abbrev containsSpecialLinear_5 (𝒥 : MatrixCoeffCarrier g r M) := AlgebraicNumbersCondition (g + r) ⊕ elimAddCases g r M ⊕ Fin 𝒥.n
abbrev FrameElimCondition (G ω : ℕ) := Bool × Option (Fin ω) × AlgebraicNumbersCondition G
abbrev ContainsSpecialLinearImpl (𝒥 : MatrixCoeffCarrier g r M) (n ω : ℕ) := (containsSpecialLinear_5 𝒥 ⊕ FrameElimCondition (g + r) ω) ⊕ (Fin n × containsSpecialLinear_5 𝒥) ⊕ Fin ω ⊕ (Fin n × elimAddCases g r M)
def natDegreeNeEval {𝒥 : MatrixCoeffCarrier g r M} {n ω : ℕ} (x : ContainsSpecialLinearImpl 𝒥 n ω → ℂ) (ε : Bool) : Pt (g + r) := Matrix.of fun i j =>
  x (inl (inr (ε, none, (i, j)))) + ∑ s, x (inr (inr (inl s))) * x (inl (inr (ε, some s, (i, j))))
structure Germ {𝔲 : Sub r} (D : distLeAdd g r M 𝔲) (𝔮 : Lie (g + r)) (p : Pt (g + r)) (K : Subfield ℂ) (𝒥 : MatrixCoeffCarrier g r M)
    (z ω : ℕ) {u : ℕ} (S : Fin u → subalgebraInProof_3 r ℚ) (T : Pt (g + r)) (x : ContainsSpecialLinearImpl 𝒥 (z + u) ω → ℂ) : Prop where
  adm : IntegralIdentityLogCondition 𝔮 T
  mem : T ∈ 𝒥.Ω
  loc : T ∈ D.detLog F.AlgebraicNumbersImpl p
  val : ∀ k, x (inl (inl k)) = 𝒥.η T k
  rel : T * natDegreeNeEval x true = natDegreeNeEval x false
  det : (natDegreeNeEval x true).det ≠ 0
  tan : ∀ P, Over K P → eval (fun k => x (inl k)) P = 0 → ∀ j,
    ∑ k, eval (fun k => x (inl k)) (pderiv k P) * Sum.elim (fun k => x (inr (inl (j, k)))) (fun _ => 0) k = 0
  detNeEval : ∀ j, ∃ Δ : Pt (g + r), Δ.IsSymm ∧ ∀ k, x (inr (inl (j, k))) = differentiableOnGtFderiv 𝒥.η T Δ k
  arithmeticActionIdentity_3 : ∀ i k, x (inr (inl (Fin.natAdd z i, inr (inl k)))) =
    ((submoduleMatrixProjectiveVarieties (S i) k - submoduleMatrixProjectiveVarieties (S i) 𝒥.c₀ : ℚ) : ℂ) * x (inl (inl (inr (inl k))))
  inv : ∀ j j', ∑ k, x (inr (inr (inr (j, k)))) * x (inr (inl (j', inr (inl k)))) = if j = j' then 1 else 0
  min : ∀ 𝒳 : Set (Set (Pt (g + r))), 𝒳.Countable → (∀ X ∈ 𝒳, ∃ 𝔩 T, SubSubmoduleCondition 𝔩 T ∧ X = submoduleSubmodule 𝔩 T) →
    (∀ T' ∈ detEqUniv g r, co M T' 𝒥.c₀ ≠ 0 →
      (∀ f, submoduleSubmodule_2 K f → f (F.totalDegreeEqAeval (co M) 𝒥.c₀ T) = 0 → f (F.totalDegreeEqAeval (co M) 𝒥.c₀ T') = 0) → T' ∈ ⋃₀ 𝒳) →
    ∃ X ∈ 𝒳, T ∈ X ∧ ∀ 𝔩, SubSubmoduleCondition 𝔩 T → X ⊆ submoduleSubmodule 𝔩 T → ω ≤ minpolyIdentity (𝔩 ⊓ lieInProof_2 𝔲 T) T

theorem analyticAtGtMatrix_2 (b1Impl : B1Impl) (𝒥 : MatrixCoeffCarrier g r M) {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {B : E → normedAddCommGroupNormedSpace_2 (g + r)} {w : E}
    (hB : AnalyticAt ℂ B w) (h : ∀ᶠ s in 𝓝 w, Matrix.of (B s) ∈ 𝒥.Ω) (k : containsSpecialLinear_5 𝒥) :
    AnalyticAt ℂ (fun s => 𝒥.η (Matrix.of (B s)) k) w ∧ ∀ y, HasDerivAt (fun t : ℂ => 𝒥.η (Matrix.of (B (w + t • y))) k)
      (differentiableOnGtFderiv 𝒥.η (Matrix.of (B w)) (Matrix.of (fderiv ℂ B w y)) k) 0 := by
  obtain ⟨m1, prodEqMul, -, ψ, a1, a2⟩ := 𝒥.op _ h.self_of_nhds
  have hm := h.mono fun s hs => (𝒥.op _ hs).1
  obtain ⟨Ψ, p1, p2⟩ : ∃ Ψ : normedAddCommGroupNormedSpace_2 (g + r) → ℂ, AnalyticAt ℂ Ψ (B w) ∧
      ∀ᶠ T' : Pt (g + r) in 𝓝[detEqUniv g r] (Matrix.of (B w)), 𝒥.η T' k = Ψ T' := by
    rcases k with k | k | k
    · exact ⟨fun T' => T' k.1 k.2, analyticAt_pi_iff.1 (analyticAt_pi_iff.1
        (analyticAt_id : AnalyticAt ℂ (fun (T' : normedAddCommGroupNormedSpace_2 (g + r)) i j => T' i j) (B w)) k.1) k.2,
        Eventually.of_forall fun _ => rfl⟩
    · exact ⟨_, analyticAtGtMatrix_3 b1Impl m1 prodEqMul k, Eventually.of_forall fun _ => rfl⟩
    · exact ⟨fun T' => ψ T' k, analyticAt_pi_iff.1 a1 k, a2.mono fun T' e => congrFun e k⟩
  have t : Tendsto (fun s => Matrix.of (B s)) (𝓝 w) (𝓝[detEqUniv g r] (Matrix.of (B w))) :=
    tendsto_nhdsWithin_iff.2 ⟨hB.continuousAt, hm⟩
  have e : (fun s => 𝒥.η (Matrix.of (B s)) k) =ᶠ[𝓝 w] Ψ ∘ B := t.eventually p2
  have analyticAtGtPolynomial := (p1.comp hB).congr e.symm
  refine ⟨analyticAtGtPolynomial, fun y => ?_⟩
  have e2 : (fun t : ℂ => 𝒥.η (Matrix.of (B w) + t • Matrix.of (fderiv ℂ B w y)) k) =ᶠ[𝓝 0]
      fun t => Ψ (B w + t • fderiv ℂ B w y) :=
    (tendstoGtAdd_3 m1 (matrixFderiv_2 hB.differentiableAt (hm.mono fun _ a => a.1) y)).eventually p2
  rw [differentiableOnGtFderiv, e2.deriv_eq, (hasDerivAtGtFderiv_5 p1.differentiableAt _).deriv]
  have := hasDerivAtGtFderiv_5 analyticAtGtPolynomial.differentiableAt y
  rwa [e.fderiv_eq, fderiv_comp w p1.differentiableAt hB.differentiableAt] at this

theorem arithmeticActionSubsetSubmodule (G : DomIntegralIdentityFinFaceData) (l : submoduleFrame) {𝔲 : Sub r} (hu : ∀ S ∈ 𝔲, S.IsSymm) {γ : submoduleAddSubmonoid (g + r)} (hγ : baseVarInProof γ)
    {T : Pt (g + r)} (hT : T ∈ detEqUniv g r) : (∃ 𝔩 T', SubSubmoduleCondition 𝔩 T' ∧ arithmeticActionImpl γ.1 '' submoduleSubmodule (lieInProof_2 𝔲 T) T = submoduleSubmodule 𝔩 T') ∧
    (T ∈ arithmeticActionImpl γ.1 '' submoduleSubmodule (lieInProof_2 𝔲 T) T → arithmeticActionImpl γ.1 '' submoduleSubmodule (lieInProof_2 𝔲 T) T ⊆ submoduleSubmodule (lieInProof_2 𝔲 T) T) := by
  have A := (((l.extInProof_3 g r).2.2 T hT).2.2.2.2.2 𝔲 hu).1
  obtain ⟨t1, t2, t3Impl, univPiFinset⟩ := (traceDivisibility G l hγ (derivationLie G l hγ 𝔲 hT)).2.2 T hT
  refine ⟨⟨_, _, t1 (A.inlEqMvPolynomial l), t3Impl⟩, fun h => ?_⟩
  rw [t3Impl] at h ⊢
  have A' := (t2 A).submoduleSubmoduleIff.1 h
  rw [← (t2 A).matrixIdentity_28 A']
  refine ((l.extInProof_12 g r _ T (A'.inlEqMvPolynomial l)).2.2.2.1 _ (A.inlEqMvPolynomial l)).2.2.2.1.2 ?_
  rw [(t2 A).minpolyIdentityIdentity l A', univPiFinset]
  exact minpolyIdentityBound (le_inf (sup_le (A'.subDepLeU l) le_sup_right) le_rfl) T

def LieMvPolynomialCondition_2 : Prop := ∀ {g r M : ℕ} {c : ℝ} {𝒯 : Finset (Finset (toLexInProof g M))}, ValuationCondition g M c 𝒯 →
  ∀ {𝔲 : Sub r} {D : distLeAdd g r M 𝔲}, D.Spec → ∀ {𝔮 : Lie (g + r)}, detNeAlgebraMap g 𝔲 ≤ 𝔮 → ∀ {𝒮 : Set (MatrixCoeffCarrier g r M)},
    (∀ T ∈ detEqUniv g r, ∃ 𝒥 ∈ 𝒮, T ∈ 𝒥.Ω) → ∀ {u : ℕ} {S : Fin u → subalgebraInProof_3 r ℚ}, (∀ i, S i ∈ 𝔲) →
    (∀ a : Fin u → ℂ, ∑ i, a i • matrixInProof_12 (matrixInProof_4 (S i)) = 0 → ∀ i, a i = 0) → ∀ {p : Pt (g + r)}, IntegralIdentityLogCondition 𝔮 p →
      ∃ 𝒥 ∈ 𝒮, ∃ ω ∈ Set.Iic (minpolyIdentity 𝔮 p), ∃ T x, Germ D 𝔮 p 𝒥.k₀ 𝒥 (D.aevalLeMul p) ω S T x
end OptimalSubvarieties
