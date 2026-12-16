import P.SiegelModularVarieties.UniformizingMaps.BijSuperset

set_option autoImplicit false
noncomputable section
namespace MixedShimura.G
open Matrix MvPolynomial Filter Topology Set
open PureShimura.G (MatrixCondition_13 IsOpenAnalyticOnNhdSpanCountableTo zeroLocusEqEval evalIff_12 gNeRename filterEqX_2 hom intermediateFieldIdentity_7 aevalEqEval evalIdentity_48 analyticOnNhdGtMvPolynomial cardBound_26)
open SiegelModularVarieties.F (isHomogeneousIdentity totalDegreeEqAeval existsDifferentiableOnMetric aevalIdentity_26)
open SymplecticEmbeddingZilberPink.ToCConjOfRealTheory (subringInProof_2)
variable {N : Type} [Fintype N] [DecidableEq N]

def fderivGt {m : ℕ} (c : Option (Fin m) × Option (Fin m) → Matrix N N ℂ) (η : Fin m → ℂ) : Matrix N N ℂ :=
  ∑ a, (a.1.elim 1 η * a.2.elim 1 η) • c a
theorem fderivGtIdentity_2 {m : ℕ} (H : Matrix N N ℂ) (l : Option (Fin m) × Option (Fin m) → Matrix N N ℂ) (η : Fin m → ℂ) :
    fderivGt (fun a => H * l a) η = H * fderivGt l η := by simp only [fderivGt, Finset.mul_sum, mul_smul_comm]

abbrev subringMvPolynomial (σ N : Type) (m : ℕ) := (σ ⊕ (Option (Fin m) × Option (Fin m)) × N × N) ⊕ Fin m ⊕ N × N
def isAlgebraicIff {σ R : Type} [CommRing R] {m : ℕ} (z : subringMvPolynomial σ N m → R) : Matrix N N R :=
  ∑ a : Option (Fin m) × Option (Fin m), ((a.1.elim 1 fun i => z (.inr (.inl i))) * a.2.elim 1 fun i => z (.inr (.inl i))) •
    of fun p q => z (.inl (.inr (a, p, q)))
def addSubgroupInProof_5 {κ σ : Type} (e : κ → σ) (m : ℕ) (I : Ideal (MvPolynomial κ ℂ)) (π ε : Matrix N N ℂ) : Set (subringMvPolynomial σ N m → ℂ) :=
  {z | z ∘ Sum.inl ∘ Sum.inl ∘ e ∈ zeroLocus ℂ I ∧ ((1 - π) * isAlgebraicIff z = 0 ∧ isAlgebraicIff z * (of fun p q => z (.inr (.inr (p, q)))) = π) ∧
    ε * isAlgebraicIff z = isAlgebraicIff z * ε}
theorem evalIffAddSubgroup {κ σ : Type} (e₀ : κ → σ) (m : ℕ) (I : Ideal (MvPolynomial κ ℂ)) (π ε : Matrix N N ℂ) :
    ∃ 𝓔 : Set (MvPolynomial (subringMvPolynomial σ N m) ℂ), ∀ z, (∀ f ∈ 𝓔, eval z f = 0) ↔ z ∈ addSubgroupInProof_5 e₀ m I π ε := by
  let P := MvPolynomial (subringMvPolynomial σ N m) ℂ
  refine ⟨rename (Sum.inl ∘ Sum.inl ∘ e₀) '' I ∪ (((range fun p : N × N => ((1 - π).map C * isAlgebraicIff X : Matrix N N P) p.1 p.2) ∪
    range fun p : N × N => (isAlgebraicIff X * (of fun p q => X (.inr (.inr (p, q)))) - π.map C : Matrix N N P) p.1 p.2) ∪
    range fun p : N × N => (ε.map C * isAlgebraicIff X - isAlgebraicIff X * ε.map C : Matrix N N P) p.1 p.2), fun z => ?_⟩
  have e : ∀ p q, eval z (isAlgebraicIff X p q) = isAlgebraicIff z p q := fun p q => by
    simp only [isAlgebraicIff, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, map_sum, map_mul, of_apply, eval_X]
    exact Finset.sum_congr rfl fun ⟨a, a'⟩ _ => by cases a <;> cases a' <;> simp
  simp only [mem_union, or_imp, forall_and, forall_mem_image, forall_mem_range, Prod.forall, eval_rename, Matrix.sub_apply π,
    Matrix.mul_apply, Matrix.sub_apply (_ * _), map_sub, map_sum, map_mul, e, map_apply, eval_C, of_apply, eval_X, sub_eq_zero]
  exact and_congr Iff.rfl (and_congr (and_congr Matrix.ext_iff Matrix.ext_iff) Matrix.ext_iff)

def primrecGtUnpair_2 {κ ν : Type} (x : κ → ℂ) (H : Matrix N N ℂ) (l : ν → Matrix N N ℂ) : κ ⊕ ν × N × N → ℂ :=
  Sum.elim x fun p => (H * l p.1) p.2.1 p.2.2
theorem elimIffZeroLocus {κ σ : Type} {e : κ → σ} {m : ℕ} {I : Ideal (MvPolynomial κ ℂ)} {π ε H : Matrix N N ℂ} {x : σ → ℂ} {l}
    {r : Fin m ⊕ N × N → ℂ} : Sum.elim (primrecGtUnpair_2 x H l) r ∈ addSubgroupInProof_5 e m I π ε ↔ x ∘ e ∈ zeroLocus ℂ I ∧
      ((1 - π) * (H * fderivGt l fun i => r (.inl i)) = 0 ∧ (H * fderivGt l fun i => r (.inl i)) * (of fun p q => r (.inr (p, q))) = π) ∧
      ε * (H * fderivGt l fun i => r (.inl i)) = (H * fderivGt l fun i => r (.inl i)) * ε := by
  rw [← fderivGtIdentity_2]; rfl
theorem valuationBound {H π p : Matrix N N ℂ} (d : H.det ≠ 0) (x2Impl : π * H * p = H * p) (powBoundInProof_2 : p * H⁻¹ * π = H⁻¹ * π) (Q u : Matrix N N ℂ) :
    ((1 - π) * (H * Q) = 0 ∧ H * Q * u = π → (1 - p) * Q = 0 ∧ ∃ u, Q * u = p) ∧
      ((1 - p) * Q = 0 ∧ Q * u * p = p → (1 - π) * (H * Q) = 0 ∧ H * Q * (u * H⁻¹ * π) = π) := by
  have cn := fun A : Matrix N N ℂ => nonsing_inv_mul_cancel_left H A d.isUnit
  simp only [sub_mul, one_mul, sub_eq_zero]
  refine ⟨fun ⟨z2Impl, powMemAddSubmonoid⟩ => ⟨?_, u * (H * p), (cn _).symm.trans ?_⟩, fun ⟨q1Impl, q2Impl⟩ => ⟨?_, ?_⟩⟩
  · have e : Q = H⁻¹ * π * (H * Q) := by rw [mul_assoc, ← z2Impl, cn]
    calc Q = H⁻¹ * π * (H * Q) := e
      _ = p * (H⁻¹ * π * (H * Q)) := by rw [← mul_assoc p, ← mul_assoc p, powBoundInProof_2]
      _ = p * Q := by rw [← e]
  · rw [show H * (Q * (u * (H * p))) = H * Q * u * H * p by simp only [mul_assoc], powMemAddSubmonoid, x2Impl, cn]
  · calc H * Q = H * p * Q := by rw [mul_assoc, ← q1Impl]
      _ = π * H * p * Q := by rw [x2Impl]
      _ = π * (H * Q) := by rw [mul_assoc, ← q1Impl, mul_assoc]
  · calc H * Q * (u * H⁻¹ * π) = H * Q * (u * (p * H⁻¹ * π)) := by rw [powBoundInProof_2, mul_assoc u]
      _ = H * (Q * u * p * H⁻¹ * π) := by simp only [mul_assoc]
      _ = π := by rw [q2Impl, powBoundInProof_2, mul_nonsing_inv_cancel_left _ _ d.isUnit]

theorem matrixGt_59 {ι κ μ : Type} (ν : Type) [Fintype ι] [Fintype κ] [Fintype μ] [Fintype ν] {Ω : Set (ι → ℂ)}
    {x : (ι → ℂ) → κ → ℂ} {H : (ι → ℂ) → Matrix N N ℂ} {submoduleExpIdentity_4 : μ → (ι → ℂ) → ι → ℂ} {a : μ → κ → MvPolynomial κ ℂ}
    {B : μ → Matrix N N (MvPolynomial κ ℂ)} (op : IsOpen Ω)
    (on : ∀ z, (∀ f, (∀ v ∈ Ω, eval (x v) f = 0) → eval z f = 0) → ∃ v ∈ Ω, x v = z)
    (g : ∀ v ∈ Ω, (∀ o, AnalyticAt ℂ (fun v => x v o) v) ∧ (H v).det ≠ 0 ∧ (∀ p q, AnalyticAt ℂ (fun v => H v p q) v) ∧
      (∀ z, ∃ r : μ → ℂ, z = ∑ k, r k • submoduleExpIdentity_4 k v) ∧ ∀ k, AnalyticAt ℂ (submoduleExpIdentity_4 k) v ∧
        (∀ o, fderiv ℂ (fun v => x v o) v (submoduleExpIdentity_4 k v) = eval (x v) (a k o)) ∧
        ∀ p q, fderiv ℂ (fun v => H v p q) v (submoduleExpIdentity_4 k v) = ((B k).map (eval (x v)) * H v) p q) :
    ∃ a', IsOpenAnalyticOnNhdSpanCountableTo Ω (fun (l : ν → Matrix N N ℂ) v => primrecGtUnpair_2 (x v) (H v) l) submoduleExpIdentity_4 a' := by
  have analyticAtGtPolynomial : ∀ l : ν → Matrix N N ℂ, ∀ v ∈ Ω, ∀ i, AnalyticAt ℂ (fun v => primrecGtUnpair_2 (x v) (H v) l i) v := fun l v u => by
    rintro (o | p)
    exacts [(g v u).1 o, subringInProof_2.mul (g v u).2.2.1 (subringInProof_2.const _) _ _]
  refine ⟨fun k => Sum.elim (fun o => rename Sum.inl (a k o)) fun p => ∑ r, rename Sum.inl (B k p.2.1 r) * X (.inr (p.1, r, p.2.2)),
    op, ⟨fun l v u => analyticAt_pi_iff.2 (analyticAtGtPolynomial l v u), fun k v u => ((g v u).2.2.2.2 k).1⟩, fun v u => (g v u).2.2.2.1,
    fun l k v u => ?_, fun z u => ?_⟩
  · obtain ⟨-, -, x1, -, x2Impl⟩ := g v u
    rw [fderiv_pi fun i => (analyticAtGtPolynomial l v u i).differentiableAt]
    funext i
    rcases i with o | p
    · exact ((x2Impl k).2.1 o).trans (aevalEqEval _ _ _).symm
    · refine (DFunLike.congr_fun (HasFDerivAt.fun_sum (u := Finset.univ) fun r _ =>
        (x1 p.2.1 r).differentiableAt.hasFDerivAt.mul_const (l p.1 r p.2.2)).fderiv (submoduleExpIdentity_4 k v)).trans ?_
      simp only [ContinuousLinearMap.sum_apply, ContinuousLinearMap.smul_apply, smul_eq_mul, (x2Impl k).2.2, Sum.elim_inr,
        map_sum, map_mul, primrecGtUnpair_2, aevalEqEval, eval_X, mul_comm (l p.1 _ _)]
      exact congrFun (congrFun (Matrix.mul_assoc ((B k).map (eval (x v))) (H v) (l p.1)) p.2.1) p.2.2
  · obtain ⟨v, y1Impl, hRLeY⟩ := on (z ∘ Sum.inl) fun f y => (eval_rename Sum.inl z f).symm.trans (u (rename Sum.inl f)
      fun l v m => (aevalEqEval _ _ _).trans (y v m))
    refine ⟨fun a => (H v)⁻¹ * of fun p q => z (.inr (a, p, q)), v, y1Impl, funext ?_⟩
    rintro (o | p)
    exacts [congrFun hRLeY o, congrFun (congrFun (mul_nonsing_inv_cancel_left _ _ (g v y1Impl).2.1.isUnit) _) _]

def CorollariesLogCotangentCarrier (p ε Q : Matrix N N ℂ) : Prop := ((1 - p) * Q = 0 ∧ ∃ u, Q * u = p) ∧ ε * Q = Q * ε
def HasDerivAtCondition {ι κ : Type} [Fintype ι] (O : Set (ι → ℂ)) (y : (ι → ℂ) → κ → ℂ) (p : (ι → ℂ) → Matrix N N ℂ) (π ε : Matrix N N ℂ) : Prop :=
  IsOpen O ∧ ∃ (σ : Type) (_ : Fintype σ) (e : κ → σ) (x : (ι → ℂ) → σ → ℂ) (H : (ι → ℂ) → Matrix N N ℂ) (submoduleExpIdentity_4 : ι → (ι → ℂ) → ι → ℂ)
    (a : ι → σ → MvPolynomial σ ℂ) (B : ι → Matrix N N (MvPolynomial σ ℂ)),
    (∀ z, (∀ f, (∀ v ∈ O, eval (x v) f = 0) → eval z f = 0) → ∃ v ∈ O, x v = z) ∧ ∀ v ∈ O,
    (x v ∘ e = y v ∧ π * H v * p v = H v * p v ∧ p v * (H v)⁻¹ * π = (H v)⁻¹ * π ∧ ε * H v = H v * ε) ∧
      (∀ o, AnalyticAt ℂ (fun v => x v o) v) ∧ (H v).det ≠ 0 ∧ (∀ p q, AnalyticAt ℂ (fun v => H v p q) v) ∧
      (∀ z, ∃ r : ι → ℂ, z = ∑ k, r k • submoduleExpIdentity_4 k v) ∧ ∀ k, AnalyticAt ℂ (submoduleExpIdentity_4 k) v ∧
        (∀ o, fderiv ℂ (fun v => x v o) v (submoduleExpIdentity_4 k v) = eval (x v) (a k o)) ∧
        ∀ p q, fderiv ℂ (fun v => H v p q) v (submoduleExpIdentity_4 k v) = ((B k).map (eval (x v)) * H v) p q

set_option maxHeartbeats 800000 in
theorem ssubsetOfNe (k1Impl : SiegelModularVarieties.F.submoduleMatrix_9) (k2Impl : SiegelModularVarieties.F.ModelClosedConditionCondition_2) (kroneckerMapEqTrace : SiegelModularVarieties.F.ModelClosedConditionCondition) (n1 : SiegelModularVarieties.F.submoduleMatrix) (t1 : SiegelModularVarieties.ElimPolynomialCondition) (autExpIdentity : MatrixCondition_13) {A κ Λ ι : Type} [Fintype κ]
    [Fintype ι] [Countable Λ] {𝒳 : Set A} {θ : A → κ → ℂ} {𝒯} {submoduleInProof_61 : Set A → Prop} {SubSubmoduleCondition : Λ → A → Prop} {ws : Λ → A → Set A}
    {fixedFieldMemIcc : Set A → Set A} {Ω : Set (ι → ℂ)} {pt : (ι → ℂ) → A} {pl : A → Matrix N N ℂ} {π ε : Matrix N N ℂ} {mU : Λ → ℕ}
    (finsuppAntidiagIffDegree : SiegelModularVarieties.F.ModelInProof 𝒳 θ 𝒯) (hBallMembership_2 : ∀ S, submoduleInProof_61 S ↔ ∃ U y, SubSubmoduleCondition U y ∧ S = fixedFieldMemIcc (ws U y)) (s0 : SiegelModularVarieties.F.ClosedConditionIsLeastCondition 𝒳 (isHomogeneousIdentity θ) submoduleInProof_61)
    (evalEqFderiv : ∀ W (𝒞 : Set (Set A)), SiegelModularVarieties.F.Subvariety 𝒳 (isHomogeneousIdentity θ) W → 𝒞.Countable → (∀ Z ∈ 𝒞, SiegelModularVarieties.F.ClosedImpl 𝒳 (isHomogeneousIdentity θ) Z) → W ⊆ ⋃₀ 𝒞 →
      ∃ Z ∈ 𝒞, W ⊆ Z)
    (alg : ∀ U y, SubSubmoduleCondition U y → SiegelModularVarieties.F.Subvariety 𝒳 (isHomogeneousIdentity θ) (fixedFieldMemIcc (ws U y)) ∧ SiegelModularVarieties.F.dim 𝒳 (isHomogeneousIdentity θ) (fixedFieldMemIcc (ws U y)) = mU U)
    (rel : ∀ c₀ U, ∃ 𝓡 : Finset (MvPolynomial (κ ⊕ κ) ℂ), ∀ p ∈ 𝒳, ∀ q ∈ 𝒳, θ p c₀ ≠ 0 → θ q c₀ ≠ 0 →
      ((∀ f ∈ 𝓡, eval (Sum.elim (totalDegreeEqAeval θ c₀ p) (totalDegreeEqAeval θ c₀ q)) f = 0) ↔ ∃ y, SubSubmoduleCondition U y ∧ p ∈ fixedFieldMemIcc {y} ∧ q ∈ fixedFieldMemIcc (ws U y)))
    (bot : ∃ U, ∀ y ∈ 𝒳, SubSubmoduleCondition U y ∧ ∀ z ∈ fixedFieldMemIcc (ws U y), z ∈ 𝒳 ∧ SiegelModularVarieties.IdealIndRenameBindData (θ y) (θ z)) (topIdentity_2 : ∀ S, S ⊆ fixedFieldMemIcc S)
    (logLeFinrank : ∀ U p, {y | SubSubmoduleCondition U y ∧ p ∈ fixedFieldMemIcc {y}}.Countable) (isOpenInProof_38 : IsOpen Ω) (mem : ∀ v ∈ Ω, pt v ∈ 𝒳)
    (continuousLinearMapInProof : ∀ i, AnalyticOnNhd ℂ (fun v => θ (pt v) i) Ω)
    (idealIdentity : ∀ y₁ ∈ 𝒳, ∃ (c₀ : κ) (k : ℕ) (h : MvPolynomial κ ℂ), h.IsHomogeneous k ∧ eval (θ y₁) h ≠ 0 ∧
      (∀ y ∈ 𝒳, eval (θ y) h ≠ 0 → θ y c₀ ≠ 0) ∧ ∃ 𝒪 : Set (Set (ι → ℂ)), 𝒪.Finite ∧
      (∀ v ∈ Ω, eval (θ (pt v)) h ≠ 0 → ∃ O ∈ 𝒪, v ∈ O) ∧ ∀ O ∈ 𝒪, (∀ v ∈ O, v ∈ Ω ∧ θ (pt v) c₀ ≠ 0) ∧
        HasDerivAtCondition O (fun v => totalDegreeEqAeval θ c₀ (pt v)) (fun v => pl (pt v)) π ε)
    (sec : ∀ W W' c₀ U y, SiegelModularVarieties.F.Subvariety 𝒳 (isHomogeneousIdentity θ) W → SiegelModularVarieties.F.ClosedImpl 𝒳 (isHomogeneousIdentity θ) W' → ¬ W ⊆ W' → (∀ x ∈ 𝒳, x ∉ W' → θ x c₀ ≠ 0) →
      SubSubmoduleCondition U y → W ⊆ fixedFieldMemIcc (ws U y) → ∃ (l : Option (Fin (mU U)) × Option (Fin (mU U)) → Matrix N N ℂ) (j : Fin (SiegelModularVarieties.F.dim 𝒳 (isHomogeneousIdentity θ) W) → κ)
      (s : (Fin (SiegelModularVarieties.F.dim 𝒳 (isHomogeneousIdentity θ) W) → ℂ) → ι → ℂ) (η : _ → Fin (mU U) → ℂ) (R : _ → Matrix N N ℂ),
      (∀ x ∈ 𝒳, ∀ z, CorollariesLogCotangentCarrier (pl x) ε (fderivGt l z) → x ∈ fixedFieldMemIcc (ws U y)) ∧ (AnalyticAt ℂ s 0 ∧ AnalyticAt ℂ η 0 ∧ subringInProof_2 R 0) ∧ s 0 ∈ Ω ∧
      pt (s 0) ∉ W' ∧ ∀ᶠ τ in 𝓝 0, (pt (s τ) ∈ W ∧ ((1 - pl (pt (s τ))) * fderivGt l (η τ) = 0 ∧ fderivGt l (η τ) * R τ * pl (pt (s τ)) = pl (pt (s τ))) ∧
        ε * fderivGt l (η τ) = fderivGt l (η τ) * ε) ∧ ∀ i, totalDegreeEqAeval θ c₀ (pt (s τ)) (j i) = totalDegreeEqAeval θ c₀ (pt (s 0)) (j i) + τ i)
    (as : ∀ c₀ (β : ℂ → ι → ℂ) (Q : ℂ → Matrix N N ℂ) a, SiegelModularVarieties.OpensDifferentiableAtToMulData β → SiegelModularVarieties.OpensDifferentiableAtToMulData (SiegelModularVarieties.existsNeZeroInjective Q) → SiegelModularVarieties.MvPolynomialMetricCondition a (SiegelModularVarieties.existsNeZeroInjective Q) →
      (∀ t ∈ Metric.ball (0 : ℂ) 1, (β t ∈ Ω ∧ θ (pt (β t)) c₀ ≠ 0) ∧ CorollariesLogCotangentCarrier (pl (pt (β t))) ε (Q t)) →
      (∃ t ∈ Metric.ball (0 : ℂ) 1, pt (β t) ≠ pt (β 0)) → ∃ U, SubSubmoduleCondition U (pt (β 0)) ∧ (∀ t ∈ Metric.ball (0 : ℂ) 1, pt (β t) ∈ ws U (pt (β 0))) ∧
        ∀ b, SiegelModularVarieties.MvPolynomialMetricCondition b (fun t => totalDegreeEqAeval θ c₀ (pt (β t))) → mU U + 1 ≤ a + b)
    {V} (hV : SiegelModularVarieties.F.Subvariety 𝒳 (isHomogeneousIdentity θ) V) : ∃ 𝒰 : Set Λ, 𝒰.Finite ∧ ∀ W, SiegelModularVarieties.F.Optimal 𝒳 (isHomogeneousIdentity θ) submoduleInProof_61 V W → ∃ U ∈ 𝒰, ∃ y, SubSubmoduleCondition U y ∧
      IsLeast {S | submoduleInProof_61 S ∧ W ⊆ S} (fixedFieldMemIcc (ws U y)) := by
  classical
  obtain rfl : submoduleInProof_61 = fun S => ∃ U y, SubSubmoduleCondition U y ∧ S = fixedFieldMemIcc (ws U y) := _root_.funext fun S => propext (hBallMembership_2 S)
  set submoduleInProof_61 := fun S => ∃ U y, SubSubmoduleCondition U y ∧ S = fixedFieldMemIcc (ws U y)
  obtain ⟨hN, kroneckerMapEqTrace⟩ := kroneckerMapEqTrace _ _ _ _ _ finsuppAntidiagIffDegree
  obtain ⟨i1Impl, i2Impl, i3Impl, i4Impl, powBoundInProof_12⟩ := n1 _ _ _ hN
  have mvPolynomialBound_2 : ∀ {Z}, SiegelModularVarieties.F.ClosedImpl 𝒳 (isHomogeneousIdentity θ) Z → Z ⊆ 𝒳 := fun ⟨_, _, e⟩ _ u => (e.subset u).1
  have valuationSubringValuation : ∀ {k} {P : MvPolynomial κ ℂ}, P.IsHomogeneous k → SiegelModularVarieties.F.ClosedImpl 𝒳 (isHomogeneousIdentity θ) {y ∈ 𝒳 | eval (θ y) P = 0} :=
    fun {k P} h => ⟨{fun y => eval (θ y) P}, singleton_subset_iff.2 ⟨k, P, h, fun _ => trivial, rfl⟩, by simp⟩
  have differentiableOnGtEval : ∀ {W S}, IsLeast {S | submoduleInProof_61 S ∧ W ⊆ S} S → SiegelModularVarieties.F.defect 𝒳 (isHomogeneousIdentity θ) submoduleInProof_61 W =
      (SiegelModularVarieties.F.dim 𝒳 (isHomogeneousIdentity θ) S : ℤ) - SiegelModularVarieties.F.dim 𝒳 (isHomogeneousIdentity θ) W := fun {W S} h => congrArg (fun k : ℕ => (k : ℤ) - SiegelModularVarieties.F.dim 𝒳 (isHomogeneousIdentity θ) W)
    (IsLeast.csInf_eq ⟨⟨S, h.1.1, h.1.2, rfl⟩, by rintro _ ⟨T, u, v, rfl⟩; exact i4Impl _ _ (h.2 ⟨u, v⟩)⟩)
  have dl : ∀ {W S}, submoduleInProof_61 S → W ⊆ S → SiegelModularVarieties.F.defect 𝒳 (isHomogeneousIdentity θ) submoduleInProof_61 W ≤
      (SiegelModularVarieties.F.dim 𝒳 (isHomogeneousIdentity θ) S : ℤ) - SiegelModularVarieties.F.dim 𝒳 (isHomogeneousIdentity θ) W := fun {W S} u v =>
    sub_le_sub_right (Int.ofNat_le.2 (Nat.sInf_le (by exact ⟨S, u, v, rfl⟩))) _
  have hEquivPermEqPow_2 : ∀ {W S}, SiegelModularVarieties.F.Subvariety 𝒳 (isHomogeneousIdentity θ) W → SiegelModularVarieties.F.Subvariety 𝒳 (isHomogeneousIdentity θ) S → W ⊆ S →
      SiegelModularVarieties.F.dim 𝒳 (isHomogeneousIdentity θ) S ≤ SiegelModularVarieties.F.dim 𝒳 (isHomogeneousIdentity θ) W → W = S := fun {W S} u v x y =>
    by_contra fun n => ((powBoundInProof_12 W u).2 S v (x.ssubset_of_ne n)).not_ge y
  obtain ⟨U₀, bot⟩ := bot
  have : Nonempty Λ := ⟨U₀⟩
  obtain ⟨en, residueEqZero_2⟩ := exists_surjective_nat Λ
  by_contra con
  choose W hW using fun n => not_forall.1 fun u => con ⟨en '' Iic n, (finite_Iic n).image en, u⟩
  have op := fun n => (Classical.not_imp.1 (hW n)).1
  choose S hS using fun n => s0.2 _ (op n).1
  suffices ∃ U, ∀ᶠ n in (hyperfilter ℕ : Filter ℕ), ∃ y, SubSubmoduleCondition U y ∧ S n = fixedFieldMemIcc (ws U y) by
    obtain ⟨U, h⟩ := this
    obtain ⟨k, rfl⟩ := residueEqZero_2 U
    obtain ⟨n, ⟨y, u, v⟩, x⟩ := (h.and ((eventually_ge_atTop k).filter_mono Nat.hyperfilter_le_atTop)).exists
    exact hW n fun _ => ⟨_, ⟨k, x, rfl⟩, y, u, v ▸ hS n⟩
  generalize hyperfilter ℕ = 𝒰
  clear hW con
  obtain ⟨w, hw⟩ := filterEqX_2 𝒰 (fun n => SiegelModularVarieties.F.dim 𝒳 (isHomogeneousIdentity θ) (W n)) (finite_Iic _) fun n => i4Impl _ _ (op n).2.1
  obtain ⟨m, hm⟩ := filterEqX_2 𝒰 (fun n => SiegelModularVarieties.F.dim 𝒳 (isHomogeneousIdentity θ) (S n)) (finite_Iic _) fun n => i4Impl _ _ (mvPolynomialBound_2 (s0.1 _ (hS n).1.1).1)
  rcases w with _ | w
  · refine ⟨U₀, hw.mono fun n u => ?_⟩
    obtain ⟨y, hy⟩ := (op n).1.2.1
    obtain ⟨o, o'⟩ := bot y (mvPolynomialBound_2 (op n).1.1 hy)
    have e := hEquivPermEqPow_2 (alg U₀ y o).1 (op n).1 (fun x x1 => by
      obtain ⟨valuationBound, r, -, e⟩ := o' x x1
      obtain ⟨T, t1, t2⟩ := (op n).1.1
      refine t2.superset ⟨valuationBound, fun f v => ?_⟩
      have z := (t2.subset hy).2 f v
      obtain ⟨k, P, p1, -, rfl⟩ := t1 v
      exact (congrArg (eval · P) e).trans ((hom p1 _ _).trans (mul_eq_zero_of_right _ z))) (u.le.trans (Nat.zero_le _))
    exact ⟨y, o, ((hS n).2 ⟨⟨U₀, y, o, rfl⟩, e.superset⟩).antisymm (e.subset.trans (hS n).1.2)⟩
  obtain ⟨Z₁, z1Impl, z2Impl⟩ := hN.wf {Z | SiegelModularVarieties.F.ClosedImpl 𝒳 (isHomogeneousIdentity θ) Z ∧ ∀ᶠ n in (𝒰 : Filter ℕ), W n ⊆ Z}
    ⟨V, hV.1, .of_forall fun n => (op n).2.1⟩ fun _ u => u.1
  obtain ⟨y₁, hy₁⟩ : Z₁.Nonempty := z1Impl.2.exists.elim fun n u => (op n).1.2.1.mono u
  obtain ⟨c₀, k, h, g1, g2, h0, 𝒪, subgroupInProof_2, decayLog, liftExistsNatGe⟩ := idealIdentity y₁ (mvPolynomialBound_2 z1Impl.1 hy₁)
  have hh : ∀ᶠ n in (𝒰 : Filter ℕ), ¬ W n ⊆ {y ∈ 𝒳 | eval (θ y) h = 0} := Ultrafilter.eventually_not.2 fun u =>
    g2 (z2Impl ⟨i1Impl _ _ z1Impl.1 (valuationSubringValuation g1), (z1Impl.2.and u).mono fun _ v => subset_inter v.1 v.2⟩ inter_subset_left hy₁).2.2
  choose 𝓡 addBound using rel c₀
  have idealMembership_2 : ∀ {Z}, SiegelModularVarieties.F.ClosedImpl 𝒳 (isHomogeneousIdentity θ) Z → ∀ v ∈ Ω, pt v ∉ Z → ∀ᶠ v' in 𝓝 v, v' ∈ Ω ∧ pt v' ∉ Z :=
    fun ⟨T, t1, t2⟩ v u x => by
      obtain ⟨f, f1, f2⟩ : ∃ f ∈ T, f (pt v) ≠ 0 := by_contra fun n => x (t2.superset ⟨(mem v u), fun f y =>
        by_contra fun z => n ⟨f, y, z⟩⟩)
      obtain ⟨k, P, -, -, rfl⟩ := t1 f1
      exact Eventually.and (isOpenInProof_38.mem_nhds u) (((analyticOnNhdGtMvPolynomial (γ := fun v => θ (pt v)) (fun i => continuousLinearMapInProof i v u) P).continuousAt.eventually_ne
        f2).mono fun v' y z => y ((t2.subset z).2 _ f1))
  have valueEqZero_27 : ∃ y ∈ V, θ y c₀ ≠ 0 := hh.exists.elim fun n u => (not_subset.1 u).elim fun y v =>
    ⟨y, (op n).2.1 v.1, h0 y (mvPolynomialBound_2 (op n).1.1 v.1) fun x => v.2 ⟨mvPolynomialBound_2 (op n).1.1 v.1, x⟩⟩
  replace k2Impl := (k2Impl _ _ _ _ _ finsuppAntidiagIffDegree).2 c₀
  have rangeIff_2 : ∀ y ∈ 𝒳, θ y c₀ ≠ 0 → totalDegreeEqAeval θ c₀ y ∈ zeroLocus ℂ (existsDifferentiableOnMetric θ c₀ V) → y ∈ V := fun y u v x =>
    (k2Impl.1 V hV valueEqZero_27).2.1.subset ⟨u, fun Q q k e => (mul_eq_zero.1 ((hom e _ _).symm.trans ((congrArg (eval · Q)
      (intermediateFieldIdentity_7 θ c₀ y).symm).trans (x Q q)))).resolve_left (pow_ne_zero _ (inv_ne_zero v))⟩
  have G : ∀ n, SiegelModularVarieties.F.dim 𝒳 (isHomogeneousIdentity θ) (W n) = w + 1 ∧ SiegelModularVarieties.F.dim 𝒳 (isHomogeneousIdentity θ) (S n) = m ∧
      ¬ W n ⊆ {y ∈ 𝒳 | eval (θ y) h = 0} → ∃ (l : Option (Fin m) × Option (Fin m) → Matrix N N ℂ) (j : Fin (w + 1) → κ)
      (s : (Fin (w + 1) → ℂ) → ι → ℂ) (η : _ → Fin m → ℂ) (R : _ → Matrix N N ℂ) (W' : Set A), SiegelModularVarieties.F.ClosedImpl 𝒳 (isHomogeneousIdentity θ) W' ∧
      (∃ O ∈ 𝒪, s 0 ∈ O) ∧ (∀ y ∈ V, y ∉ W' → ∀ z, CorollariesLogCotangentCarrier (pl y) ε (fderivGt l z) → y ∈ W n) ∧ (AnalyticAt ℂ s 0 ∧ AnalyticAt ℂ η 0 ∧ subringInProof_2 R 0) ∧
      ∀ᶠ τ in 𝓝 0, (s τ ∈ Ω ∧ pt (s τ) ∉ W') ∧ (pt (s τ) ∈ W n ∧ ((1 - pl (pt (s τ))) * fderivGt l (η τ) = 0 ∧
        fderivGt l (η τ) * R τ * pl (pt (s τ)) = pl (pt (s τ))) ∧ ε * fderivGt l (η τ) = fderivGt l (η τ) * ε) ∧
        ∀ i, totalDegreeEqAeval θ c₀ (pt (s τ)) (j i) = totalDegreeEqAeval θ c₀ (pt (s 0)) (j i) + τ i := fun n ⟨e1, e2, e3Impl⟩ => by
    obtain ⟨⟨U, y, o, eSImpl⟩, sub⟩ := (hS n).1
    obtain ⟨f1, f2⟩ := i2Impl _ (i1Impl _ _ hV.1 (s0.1 _ (hS n).1.1).1)
    obtain ⟨f3Impl, f4⟩ := i3Impl _ ((f1.diff (t := {W n})).insert {y ∈ 𝒳 | eval (θ y) h = 0}) (by
      rintro _ (rfl | u); exacts [valuationSubringValuation g1, u.1.1.1.1])
    have constantCoeffEqAdd := subset_sUnion_of_mem (mem_insert {y ∈ 𝒳 | eval (θ y) h = 0}
      ({Y | Maximal (fun Y => SiegelModularVarieties.F.Subvariety 𝒳 (isHomogeneousIdentity θ) Y ∧ Y ⊆ V ∩ S n) Y} \ {W n}))
    have sc := sec (W n) _ c₀ U y (op n).1 f3Impl (fun u => by
      obtain ⟨Y, rfl | ⟨y1Impl, y2⟩, v⟩ := f4 _ (op n).1 u
      · exact e3Impl v
      have x := v.ssubset_of_ne (Ne.symm y2)
      have x1 := ((op n).2.2 Y y1Impl.1.1 x (y1Impl.1.2.trans inter_subset_left)).trans_le (dl (hS n).1.1 (y1Impl.1.2.trans inter_subset_right))
      have x2Impl := (powBoundInProof_12 _ (op n).1).2 Y y1Impl.1.1 x
      rw [differentiableOnGtEval (hS n)] at x1
      omega) (fun x u v => h0 x u fun z => v (constantCoeffEqAdd ⟨u, z⟩)) o (eSImpl ▸ sub)
    rw [e1, ← (alg U y o).2, ← eSImpl, e2] at sc
    obtain ⟨l, j, s, η, R, c1, a1, a2, a3, a4Impl⟩ := sc
    refine ⟨l, j, s, η, R, _, f3Impl, decayLog _ a2 fun z => a3 (constantCoeffEqAdd ⟨mem _ a2, z⟩), fun x u v z q => ?_, a1,
      (a1.1.continuousAt.eventually (idealMembership_2 f3Impl _ a2 a3)).and a4Impl⟩
    obtain ⟨Y, y1Impl, y2⟩ := f2.subset ⟨u, c1 x (mvPolynomialBound_2 hV.1 u) z q⟩
    exact by_contra fun nn => v ⟨Y, Or.inr ⟨y1Impl, fun e => nn (e.subset y2)⟩, y2⟩
  have : Nonempty κ := ⟨c₀⟩
  choose! l j s₀ η R W' submonoidInProof G2 MvPolynomialIdealCondition subgroupInProof_6 AddValuationCondition using G
  obtain ⟨O, hO, P⟩ := (Ultrafilter.eventually_exists_mem_iff subgroupInProof_2).1 ((hw.and (hm.and hh)).mono fun n u =>
    (G2 n u).imp fun O v => And.intro v.1 (And.intro u v.2))
  obtain ⟨impLieMem, isOpenInProof_34, σ, _, e, x₀, H, submoduleExpIdentity_4, a, B, subDep_3, finrankPosTransLe⟩ := liftExistsNatGe O hO
  let φ := fun (l : Option (Fin m) × Option (Fin m) → Matrix N N ℂ) (v : ι → ℂ) => primrecGtUnpair_2 (x₀ v) (H v) l
  obtain ⟨a', F⟩ : ∃ a', IsOpenAnalyticOnNhdSpanCountableTo O φ submoduleExpIdentity_4 a' := matrixGt_59 _ isOpenInProof_34 subDep_3 fun v u => (finrankPosTransLe v u).2
  replace F := F.ext (ρ := Fin m ⊕ N × N)
  have rangeMeasure : ∀ l (v : ι ⊕ Fin m ⊕ N × N → ℂ), v ∘ Sum.inl ∈ O → Sum.elim (φ l (v ∘ Sum.inl)) (v ∘ Sum.inr) ∘ Sum.inl ∘ Sum.inl ∘ e =
    totalDegreeEqAeval θ c₀ (pt (v ∘ Sum.inl)) := fun l v u => (finrankPosTransLe _ u).1.1
  have zc : ∀ l (v : ι ⊕ Fin m ⊕ N × N → ℂ), v ∘ Sum.inl ∈ O → Sum.elim (φ l (v ∘ Sum.inl)) (v ∘ Sum.inr) ∈ addSubgroupInProof_5 e m (existsDifferentiableOnMetric θ c₀ V) π ε →
      pt (v ∘ Sum.inl) ∈ V ∧ CorollariesLogCotangentCarrier (pl (pt (v ∘ Sum.inl))) ε (fderivGt l fun i => v (.inr (.inl i))) := fun l v u z => by
    obtain ⟨⟨x0, x2Impl, powBoundInProof_2, powBoundInProof_8⟩, -, x1, -⟩ := finrankPosTransLe _ u
    refine (elimIffZeroLocus.1 z).imp (fun z => rangeIff_2 _ (mem _ (impLieMem _ u).1) (impLieMem _ u).2 ((congrArg (· ∈ _) x0).mp z))
      (And.imp (valuationBound x1 x2Impl powBoundInProof_2 _ _).1 fun z => ((isUnit_iff_isUnit_det _).2 x1.isUnit).mul_left_cancel ?_)
    rwa [← mul_assoc ε, powBoundInProof_8, mul_assoc, mul_assoc] at z
  let s := fun n τ => Sum.elim (s₀ n τ) (Sum.elim (η n τ) fun p : N × N => (R n τ * (H (s₀ n τ))⁻¹ * π) p.1 p.2)
  have MvPolynomialTotalDegreeCondition_6 := fun n u (v : s₀ n 0 ∈ O) => (AddValuationCondition n u).and ((subgroupInProof_6 n u).1.continuousAt.eventually (isOpenInProof_34.mem_nhds v))
  obtain ⟨j₀, hj⟩ := filterEqX_2 𝒰 j finite_univ fun _ => trivial
  obtain ⟨A, hA⟩ := evalIff_12 (existsDifferentiableOnMetric θ c₀ V : Set (MvPolynomial κ ℂ))
  obtain ⟨l₀, β, t₀, b0Impl, b1Impl, b2Impl, b3Impl, b, b4Impl, pointSubmoduleLePow⟩ := zeroLocusEqEval autExpIdentity F (Sum.inl ∘ Sum.inl ∘ e) j₀ 𝒰 l s (evalIffAddSubgroup e m (existsDifferentiableOnMetric θ c₀ V) π ε)
    ((countable_iUnion fun U => (𝓡 U).countable_toSet).union (A.countable_toSet.image (rename Sum.inr)))
    ((P.and hj).mono fun n u => ⟨analyticAt_pi_iff.2 (by
      obtain ⟨a1, a2, a3⟩ := subgroupInProof_6 n u.1.1
      have x := (finrankPosTransLe _ u.1.2).2.2
      rintro (i | i | p)
      exacts [analyticAt_pi_iff.1 a1 i, analyticAt_pi_iff.1 a2 i,
        (subringInProof_2.mul a3 fun p q => (subringInProof_2.fderivIdentity x.2.1 x.1 p q).comp a1).mul (subringInProof_2.const _) p.1 p.2]), u.1.2, (MvPolynomialTotalDegreeCondition_6 n u.1.1 u.1.2).mono fun τ v => by
      obtain ⟨⟨x0, x2Impl, powBoundInProof_2, powBoundInProof_8⟩, -, x1, -⟩ := finrankPosTransLe _ v.2
      refine ⟨elimIffZeroLocus.2 ⟨fun f y => y _ ⟨_, ⟨(op n).2.1 v.1.2.1.1, (impLieMem _ v.2).2⟩, x0.symm⟩, (valuationBound x1 x2Impl powBoundInProof_2 _ _).2 v.1.2.1.2.1, ?_⟩, fun i =>
        (congrFun x0 _).trans ((u.2 ▸ v.1.2.2 i).trans (congrArg (· + τ i) (congrFun (finrankPosTransLe _ u.1.2).1.1 _).symm))⟩
      exact (mul_assoc _ _ _).symm.trans ((congrArg (· * _) powBoundInProof_8).trans ((mul_assoc _ _ _).trans
        ((congrArg _ v.1.2.1.2.2).trans (mul_assoc _ _ _).symm)))⟩)
  have hβ : SiegelModularVarieties.OpensDifferentiableAtToMulData β := differentiableOn_pi.1 b1Impl.differentiableOn
  have z0 := Metric.mem_ball_self (x := (0 : ℂ)) one_pos
  have valueNeZero_6 := fun t u => impLieMem _ (b3Impl t u).1
  rw [rangeMeasure _ _ (b3Impl 0 z0).1, rangeMeasure _ _ (b3Impl t₀ b0Impl).1] at b2Impl pointSubmoduleLePow
  have natDegreeEqEval : ∀ p : N × N, ∃ f : MvPolynomial (Fin m) ℂ, ∀ z, eval z f = fderivGt l₀ z p.1 p.2 := fun p =>
    ⟨∑ a : Option (Fin m) × Option (Fin m), a.1.elim 1 X * a.2.elim 1 X * C (l₀ a p.1 p.2), fun z => by
      simp only [fderivGt, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, map_sum, map_mul, eval_C]
      exact Finset.sum_congr rfl fun ⟨a, a'⟩ _ => by cases a <;> cases a' <;> simp⟩
  have hq : SiegelModularVarieties.OpensDifferentiableAtToMulData (SiegelModularVarieties.existsNeZeroInjective fun t => fderivGt l₀ fun i => β t (.inr (.inl i))) := fun p => (natDegreeEqEval p).elim fun f e =>
    DifferentiableOn.congr (fun t u => (analyticOnNhdGtMvPolynomial (γ := fun t i => β t (.inr (.inl i)))
      (fun i => analyticAt_pi_iff.1 (b1Impl t u) _) f).differentiableAt.differentiableWithinAt) fun t _ => (e _).symm
  obtain ⟨U, o, u1, primrecGtUnpair⟩ := as c₀ (fun t => β t ∘ Sum.inl) _ _ (fun i => hβ _) hq
    ((t1 _ _ _ (fun t i => β t (.inr (.inl i))) _ (fun i => hβ _) hq (cardBound_26 _)).2 fun p => (natDegreeEqEval p).elim fun f e =>
      ⟨Polynomial.X - Polynomial.C f, ⟨0, z0, ((Polynomial.monic_X_sub_C f).map _).ne_zero⟩, fun t _ => by simp [e, SiegelModularVarieties.existsNeZeroInjective]⟩)
    (fun t u => ⟨valueNeZero_6 t u, (zc l₀ _ (b3Impl t u).1 (b3Impl t u).2).2⟩) ⟨t₀, b0Impl, fun e => b2Impl (congrArg (totalDegreeEqAeval θ c₀) e)⟩
  have elimBound_4 := primrecGtUnpair b fun i => (b4Impl i).imp fun f x => ⟨x.1, fun t u => by simpa only [rangeMeasure _ _ (b3Impl t u).1] using x.2 t u⟩
  rw [Fintype.card_fin] at elimBound_4
  refine ⟨U, (P.and pointSubmoduleLePow).mono fun n u => ?_⟩
  obtain ⟨τ, ⟨Y, y1Impl, y2, hRLeY⟩, v, elimInr_5⟩ := (u.2.and_eventually (MvPolynomialTotalDegreeCondition_6 n u.1.1 u.1.2)).exists
  rw [rangeMeasure _ (s n τ) elimInr_5] at y2
  replace u := u.1
  have pXImpl : pt (s n τ ∘ Sum.inl) ∈ 𝒳 := mem _ v.1.1
  have p0 : θ (pt (s n τ ∘ Sum.inl)) c₀ ≠ 0 := (impLieMem _ elimInr_5).2
  have hZeroLocusEqEvalIdentity : ∀ q ∈ Y, q ∈ zeroLocus ℂ (existsDifferentiableOnMetric θ c₀ V) := fun q x => (hA q).1 fun f y => (evalIdentity_48 _ q f).symm.trans
    ((y2 q x).1 _ (Or.inr ⟨f, y, rfl⟩) ((evalIdentity_48 _ _ f).trans ((hA _).2 (rangeMeasure _ _ (b3Impl t₀ b0Impl).1 ▸ (b3Impl t₀ b0Impl).2.1 :) f y)))
  have submoduleInProof_24 : ∃ y ∈ W n, θ y c₀ ≠ 0 := (not_subset.1 u.1.2.2).imp fun y v =>
    ⟨v.1, h0 y (mvPolynomialBound_2 (op n).1.1 v.1) fun x => v.2 ⟨mvPolynomialBound_2 (op n).1.1 v.1, x⟩⟩
  have hInrIdentity_12 : vanishingIdeal ℂ Y ≤ existsDifferentiableOnMetric θ c₀ (W n) := by_contra fun nn => by
    obtain ⟨g, g0Impl, idealIdentity⟩ := gNeRename k1Impl (k2Impl.1 _ (op n).1 submoduleInProof_24).1 (left_lt_sup.2 nn) ((kroneckerMapEqTrace _ c₀ (op n).1 submoduleInProof_24).symm.trans u.1.1).le j₀
    refine g0Impl (hRLeY _ ((continuous_pi fun i => continuous_apply (Sum.inl i)).continuousAt.eventually
      ((idealMembership_2 (submonoidInProof n u.1) _ v.1.1 v.1.2).and (isOpenInProof_34.mem_nhds elimInr_5))) g fun x oneMemPow powBoundInProof oneBound => (congrArg (fun y => eval (y ∘ j₀) g) (rangeMeasure _ x oneMemPow.2)).trans
        ((eval_rename j₀ (totalDegreeEqAeval θ c₀ (pt (x ∘ Sum.inl))) g).symm.trans ?_))
    have z := zc _ x oneMemPow.2 powBoundInProof
    exact (show existsDifferentiableOnMetric θ c₀ (W n) ⊔ vanishingIdeal ℂ Y ≤ RingHom.ker (eval (totalDegreeEqAeval θ c₀ (pt (x ∘ Sum.inl)))) from sup_le
      (fun f y => y _ ⟨_, ⟨MvPolynomialIdealCondition n u.1 _ z.1 oneMemPow.1.2 _ z.2, (impLieMem _ oneMemPow.2).2⟩, rfl⟩) fun f y => y _ (rangeMeasure _ x oneMemPow.2 ▸ oneBound)) idealIdentity
  generalize pt (s n τ ∘ Sum.inl) = p at pXImpl p0 y2
  let 𝒞 := ⋃ y ∈ {y | SubSubmoduleCondition U y ∧ p ∈ fixedFieldMemIcc {y}},
    {Y | Maximal (fun Y => SiegelModularVarieties.F.Subvariety 𝒳 (isHomogeneousIdentity θ) Y ∧ Y ⊆ V ∩ fixedFieldMemIcc (ws U y)) Y}
  have mvPolynomialBound : 𝒞.Countable := Countable.biUnion (logLeFinrank U p)
    fun y x => (i2Impl _ (i1Impl _ _ hV.1 (alg U y x.1).1.1)).1.countable
  have comapIffValuation : ∀ E, SiegelModularVarieties.F.Subvariety 𝒳 (isHomogeneousIdentity θ) E → (∃ y ∈ E, θ y c₀ ≠ 0) → ∀ 𝒟 ⊆ 𝒞, (∀ y ∈ E, θ y c₀ ≠ 0 → y ∈ ⋃₀ 𝒟) →
      ∃ C ∈ 𝒟, E ⊆ C := fun E e1 ⟨y, e2, e3Impl⟩ 𝒟 e4 e5 => by
    obtain ⟨C, rfl | x, x'⟩ := evalEqFderiv E _ e1 ((mvPolynomialBound.mono e4).insert {y ∈ 𝒳 | eval (θ y) (X c₀) = 0}) (by
      rintro _ (rfl | x)
      exacts [valuationSubringValuation (isHomogeneous_X ℂ c₀), (mem_iUnion₂.1 (e4 x)).elim fun _ z => z.2.1.1.1]) fun y x => by
        rw [sUnion_insert]
        exact or_iff_not_imp_left.2 fun z => e5 y x fun z' => z ⟨mvPolynomialBound_2 e1.1 x, (eval_X _).trans z'⟩
    exacts [absurd ((eval_X _).symm.trans (x' e2).2) e3Impl, ⟨C, x, x'⟩]
  obtain ⟨C, ⟨c1, c2⟩, c3Impl⟩ := comapIffValuation _ (op n).1 submoduleInProof_24 {C ∈ 𝒞 | b + w ≤ SiegelModularVarieties.F.dim 𝒳 (isHomogeneousIdentity θ) C} (sep_subset _ _) fun x x1 x2Impl => by
    have minInProof := mvPolynomialBound_2 (op n).1.1 x1
    obtain ⟨Q, q1Impl, q2Impl, q3Impl, q4Impl⟩ := (y2 (totalDegreeEqAeval θ c₀ x) (y1Impl.subset fun f y => hInrIdentity_12 y _ ⟨x, ⟨x1, x2Impl⟩, rfl⟩)).2
    obtain ⟨e1, e2⟩ := (k2Impl.2 Q ((show existsDifferentiableOnMetric θ c₀ 𝒳 ≤ existsDifferentiableOnMetric θ c₀ V from vanishingIdeal_anti_mono (image_mono fun _ z =>
      ⟨mvPolynomialBound_2 hV.1 z.1, z.2⟩)).trans (le_trans (b := vanishingIdeal ℂ (zeroLocus ℂ Q)) (fun f y z z' => hZeroLocusEqEvalIdentity z (q4Impl z') f y) (IsPrime.vanishingIdeal_zeroLocus (K := ℂ) Q).le))).2 q1Impl
      ((finsuppAntidiagIffDegree.aevalIdentity_3 x minInProof).imp fun T t => ⟨t.1, fun y => t.2 (by
        simpa [totalDegreeEqAeval, Finset.prod_eq_zero_iff, x2Impl] using q3Impl _ y)⟩)
    have algebraMapInl_3 : x ∈ aevalIdentity_26 𝒳 θ Q := ⟨minInProof, fun f y k e => (mul_eq_zero.1 ((hom e _ _).symm.trans ((congrArg (eval · f)
      (intermediateFieldIdentity_7 θ c₀ x).symm).trans (q3Impl f y)))).resolve_left (pow_ne_zero _ (inv_ne_zero x2Impl))⟩
    obtain ⟨C, c1, c2⟩ := comapIffValuation _ e1 ⟨x, algebraMapInl_3, x2Impl⟩ 𝒞 subset_rfl fun q z1Impl z2Impl => by
      have divisorsImageInr := q4Impl (a := totalDegreeEqAeval θ c₀ q) fun f y => e2.ge y _ ⟨q, ⟨z1Impl, z2Impl⟩, rfl⟩
      obtain ⟨y, oneMemPow, powBoundInProof, oneBound⟩ := (addBound U p pXImpl q z1Impl.1 p0 z2Impl).1 fun f y => (y2 _ divisorsImageInr).1 f (Or.inl (mem_iUnion.2 ⟨U, y⟩))
        ((addBound U _ (mem _ (valueNeZero_6 0 z0).1) _ (mem _ (valueNeZero_6 t₀ b0Impl).1) (valueNeZero_6 0 z0).2 (valueNeZero_6 t₀ b0Impl).2).2 ⟨_, o, topIdentity_2 _ rfl, topIdentity_2 _ (u1 t₀ b0Impl)⟩ f y)
      obtain ⟨C, c1, c2⟩ := (i2Impl _ (i1Impl _ _ hV.1 (alg U y oneMemPow).1.1)).2.subset ⟨rangeIff_2 q z1Impl.1 z2Impl (hZeroLocusEqEvalIdentity _ divisorsImageInr), oneBound⟩
      exact ⟨C, mem_iUnion₂.2 ⟨y, ⟨oneMemPow, powBoundInProof⟩, c1⟩, c2⟩
    exact ⟨C, ⟨c1, (q2Impl.trans ((kroneckerMapEqTrace _ c₀ e1 ⟨x, algebraMapInl_3, x2Impl⟩).trans (congrArg _ e2)).ge).trans (i4Impl _ _ c2)⟩, c2 algebraMapInl_3⟩
  obtain ⟨y, ⟨oneMemPow, -⟩, ofNatCond⟩ := mem_iUnion₂.1 c1
  have d1 := dl ⟨U, y, oneMemPow, rfl⟩ (ofNatCond.1.2.trans inter_subset_right)
  have d2 := (alg U y oneMemPow).2
  have d3 := u.1.1
  have mulLePow := u.1.2.1
  obtain rfl : W n = C := by_contra fun nn => by
    have := (op n).2.2 C ofNatCond.1.1 (c3Impl.ssubset_of_ne nn) (ofNatCond.1.2.trans inter_subset_left)
    rw [differentiableOnGtEval (hS n)] at this
    omega
  exact ⟨y, oneMemPow, hEquivPermEqPow_2 (s0.1 _ (hS n).1.1) (alg U y oneMemPow).1 ((hS n).2 ⟨⟨U, y, oneMemPow, rfl⟩, ofNatCond.1.2.trans inter_subset_right⟩) (by omega)⟩

end MixedShimura.G
