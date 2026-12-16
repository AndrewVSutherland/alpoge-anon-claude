import P.ShafarevichVarieties.FlatIntegralModels.IdealMapLeIffLeComap
import P.ShafarevichVarieties.FlatIntegralModels.Transfer

set_option autoImplicit false
noncomputable section
open MvPolynomial

namespace ProjectiveVarieties.W.OverIndepCondition

variable {N n d a b c : ℕ}

theorem isPrimeIffEval {K : Type} [Field K] {I : Ideal (AddSubmonoidSubmoduleCarrier N K)} (h : IdealMvPolynomialCutMoveData n d a b I) : I.IsPrime ∧ ∀ f, IsSaturated I f → f ∈ I := by
  have h1 : ∀ f, IsSaturated I f → f ∈ I := fun f hf => (h.cut f).2 fun l => by
    obtain ⟨e, he⟩ := hf l
    obtain ⟨e', heImpl⟩ := (h.cut _).1 he l
    exact ⟨e' + e, by rwa [pow_add, mul_assoc]⟩
  obtain ⟨P, h2, h3, -⟩ := h.integral K (RingHom.id K)
  rw [show (map (RingHom.id K) : AddSubmonoidSubmoduleCarrier N K →+* AddSubmonoidSubmoduleCarrier N K) = RingHom.id _ from RingHom.ext map_id, Ideal.map_id] at h3
  obtain rfl : P = I := Ideal.ext fun f => (h3 f).trans ⟨h1 f, fun hf => submoduleMatrix_10.iLeInrBound I hf⟩
  exact ⟨h2, h1⟩

theorem mvPolynomialLeFinrank (gb : SubringGenCondition) (ge : GeneratesInProof) {K L : Type} [Field K] [CharZero K] [Field L] {I : Ideal (AddSubmonoidSubmoduleCarrier N K)}
    (hM : IdealMvPolynomialCutMoveData n d a b I) (ψ : K →+* L) (ξ : Fin N → L) (hξ : ∀ f, eval₂ ψ ξ f = 0 ↔ f ∈ I) :
    ∃ (H : Fin (N - (n + 1)) → AddSubmonoidSubmoduleCarrier N K) (h : AddSubmonoidSubmoduleCarrier N K), (∀ t, H t ∈ I) ∧ h ∉ I ∧ ∀ f ∈ I, h * f ∈ gen H := by
  obtain ⟨p1, p2⟩ := isPrimeIffEval hM
  have on : subringInProof_3 I ψ ξ := ⟨fun h0 => p1.ne_top ((Ideal.eq_top_iff_one _).2 (p2 1 fun l =>
    ⟨1, (hξ _).1 (by simp [h0])⟩)), fun f => (hξ f).2⟩
  obtain ⟨m, H, e⟩ := Submodule.fg_iff_exists_fin_generating_family.1 (IsNoetherian.noetherian I)
  obtain rfl : gen H = I := e
  obtain ⟨e, γ, hc⟩ := hM.canonical
  have fr : ∀ (k : Type) [Field k] (φ : K →+* k) x, subringInProof_3 (gen H) φ x →
      (∃ (ι : Fin (N - (n + 1)) → Fin m) (κ : _), eval₂ φ x (adjugateEqPerm H ι κ) ≠ 0) ∧
        ∀ (ι : Fin (N - (n + 1) + 1) → Fin m) (κ : _), eval₂ φ x (adjugateEqPerm H ι κ) = 0 := fun k _ φ x hx => by
    obtain ⟨w, -, h1, h2, -⟩ := hc.2 k φ x hx.1 hx.2
    exact ((((gb N K _ H).1 k φ x).2 hx).2 n w ⟨h1, h2⟩).2
  obtain ⟨ι, κ, h, h1, h2⟩ := ge N _ K _ H (fun k _ φ x hx => (fr k φ x hx).1)
    (fun ι κ => submoduleMatrix_10.iLeInrBound _ ((hξ _).1 ((fr L ψ ξ on).2 ι κ))) L ψ ξ on
  exact ⟨H ∘ ι, h, fun t => Ideal.subset_span ⟨ι t, rfl⟩, fun h0 => h2 ((hξ _).2 (Ideal.mul_mem_right _ _ h0)),
    fun f hf => CardBallCondition.mulMemI h1 hf⟩

theorem swap {A k : Type} [CommRing A] [Field k] (φ : A →+* k) (x : Fin N → k) (H G : Fin c → AddSubmonoidSubmoduleCarrier N A) (h : AddSubmonoidSubmoduleCarrier N A)
    (κ : Fin c → Fin N) (hH : ∀ t, eval₂ φ x (H t) = 0) (hG : ∀ t, eval₂ φ x (G t) = 0) (h0 : eval₂ φ x h ≠ 0)
    (h1 : ∀ t, h * G t ∈ gen H) (h2 : eval₂ φ x (adjugateEqPerm G id κ) ≠ 0) :
    ∃ u, eval₂ φ x u ≠ 0 ∧ ∀ t, u * H t ∈ gen G := by
  choose M hM using fun t => CardBallCondition.matrixInProof_74 (h1 t)
  have q : eval₂ φ x h • (CardBallCondition.matrixMvPolynomial φ x G).submatrix id κ =
      (eval₂Hom φ x).mapMatrix (Matrix.of M) * (CardBallCondition.matrixMvPolynomial φ x H).submatrix id κ := by
    ext t i
    have e := CardBallCondition.natDegreeNeEval φ x (fun t => h * G t) H M hM hH t (κ i)
    simp only [Derivation.leibniz, smul_eq_mul, eval₂_add, eval₂_mul, hG, zero_mul, add_zero] at e
    exact e
  refine ⟨(Matrix.of M).det, fun e => ?_, fun t => ?_⟩
  · have q' := congrArg Matrix.det q
    rw [Matrix.det_smul, Matrix.det_mul, ← RingHom.map_det, coe_eval₂Hom, e, zero_mul, ← CardBallCondition.evalEqMatrix_4] at q'
    exact mul_ne_zero (pow_ne_zero _ h0) h2 q'
  · have e : (Matrix.of M).mulVec H = fun t => h * G t := _root_.funext fun t => (hM t).symm
    have e' := congrFun (congrArg (Matrix.of M).adjugate.mulVec e) t
    rw [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec, Pi.smul_apply,
      smul_eq_mul] at e'
    rw [e']
    have m : ∀ s, h * G s ∈ gen G := fun s => Ideal.mul_mem_left _ h (Ideal.subset_span ⟨s, rfl⟩)
    show ∑ s, (Matrix.of M).adjugate t s * (h * G s) ∈ gen G
    exact Ideal.sum_mem _ fun s _ => Ideal.mul_mem_left _ _ (m s)

section
attribute [local instance] MvPolynomial.algebraMvPolynomial
variable {A K : Type} [CommRing A] [IsDomain A] [Field K] [Algebra A K] [IsFractionRing A K]

theorem clear (h : AddSubmonoidSubmoduleCarrier N K) : ∃ (h₀ : AddSubmonoidSubmoduleCarrier N A) (u : K), u ≠ 0 ∧ map (algebraMap A K) h₀ = h * C u := by
  obtain ⟨⟨h₀, _, u, hu, rfl⟩, e⟩ := IsLocalization.surj ((nonZeroDivisors A).map (C (σ := Fin N))) h
  exact ⟨h₀, algebraMap A K u, IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hu,
    e.symm.trans (congrArg (h * ·) (map_C _ u))⟩

theorem pNeNatDegree_2 (I : Ideal (AddSubmonoidSubmoduleCarrier N A)) (f : AddSubmonoidSubmoduleCarrier N A) (h : map (algebraMap A K) f ∈ I.map (map (algebraMap A K))) :
    ∃ u : A, u ≠ 0 ∧ C u * f ∈ I := by
  obtain ⟨_, ⟨u, hu, rfl⟩, e⟩ := (IsLocalization.algebraMap_mem_map_algebraMap_iff
    ((nonZeroDivisors A).map (C (σ := Fin N))) (AddSubmonoidSubmoduleCarrier N K) I f).1 h
  exact ⟨u, nonZeroDivisors.ne_zero hu, e⟩

end

variable {A K L : Type} [CommRing A] [IsDomain A] [Field K] [CharZero K] [Algebra A K] [IsFractionRing A K] [Field L]
  {I : Ideal (AddSubmonoidSubmoduleCarrier N K)}

theorem centerInvariant (gb : SubringGenCondition) (ge : GeneratesInProof) (hM : IdealMvPolynomialCutMoveData n d a b I) (ψ : K →+* L) (ξ : Fin N → L)
    (hξ : ∀ f, eval₂ ψ ξ f = 0 ↔ f ∈ I) (G : Fin (N - (n + 1)) → AddSubmonoidSubmoduleCarrier N A) (κ : Fin (N - (n + 1)) → Fin N)
    (hG : ∀ t, map (algebraMap A K) (G t) ∈ I) (h0 : map (algebraMap A K) (adjugateEqPerm G id κ) ∉ I) :
    ∃ h : AddSubmonoidSubmoduleCarrier N A, map (algebraMap A K) h ∉ I ∧ ∀ f, map (algebraMap A K) f ∈ I → ∃ u : A, u ≠ 0 ∧ C u * (h * f) ∈ gen G := by
  obtain ⟨H, h, h1, h2, h3⟩ := mvPolynomialLeFinrank gb ge hM ψ ξ hξ
  obtain ⟨b1Impl, b2Impl, -⟩ := (gb N A _ G).2.2.2 K (algebraMap A K)
  obtain ⟨u, u1, primrecGtUnpair⟩ := swap ψ ξ H (toAffinePoint (algebraMap A K) G) h κ (fun t => (hξ _).2 (h1 t)) (fun t => (hξ _).2 (hG t))
    (fun e => h2 ((hξ _).1 e)) (fun t => h3 _ (hG t)) fun e => h0 (b2Impl _ id κ ▸ (hξ _).1 e)
  obtain ⟨h₀, v, v0, e⟩ := clear (A := A) (u * h)
  refine ⟨h₀, fun e' => ?_, fun f hf => pNeNatDegree_2 (K := K) _ _ ?_⟩
  · rw [← hξ, e, eval₂_mul, eval₂_mul, eval₂_C] at e'
    exact mul_ne_zero (mul_ne_zero u1 fun e => h2 ((hξ _).1 e)) ((map_ne_zero ψ).2 v0) e'
  · rw [← b1Impl, map_mul, e, mul_right_comm, mul_assoc u]
    exact Ideal.mul_mem_right _ _ (CardBallCondition.mulMemI primrecGtUnpair (h3 _ hf))

theorem rangeEqIdeal (constantCoeffEqAdd : IdealInrBoundCondition) (gb : SubringGenCondition) (ge : GeneratesInProof) (hM : IdealMvPolynomialCutMoveData n d a b I) (ψ : K →+* L) (ξ : Fin N → L)
    (hξ : ∀ f, eval₂ ψ ξ f = 0 ↔ f ∈ I) {q : ℕ} (G : Fin q → AddSubmonoidSubmoduleCarrier N A) (hG : ∀ j, G j ∈ I.comap (map (algebraMap A K)))
    (hr : ComplexCarrier (N - (n + 1)) G)
    (hz : ∀ (k : Type) [Field k] (φ : A →+* k) x, subringInProof_3 (gen G) φ x → subringInProof_3 (I.comap (map (algebraMap A K))) φ x)
    (ld : ∀ (k : Type) [Field k] (φ : A →+* k) (ι : Fin (N - (n + 1)) → Fin q) κ x, subringInProof_3 (gen G) φ x →
      eval₂ φ x (adjugateEqPerm G ι κ) ≠ 0 → ∃ P : Ideal (AddSubmonoidSubmoduleCarrier N A), P.IsPrime ∧ (∀ u, C u ∈ P → u = 0) ∧
        ∀ f, f ∈ P ↔ ∃ h, eval₂ φ x h ≠ 0 ∧ h * f ∈ gen (G ∘ ι)) :
    SubringGenCondition_2 (N - (n + 1)) G ∧ inrBound (gen G) = I.comap (map (algebraMap A K)) := by
  obtain ⟨p1, p2⟩ := isPrimeIffEval hM
  have p3Impl : (I.comap (map (algebraMap A K) : AddSubmonoidSubmoduleCarrier N A →+* AddSubmonoidSubmoduleCarrier N K)).IsPrime := Ideal.comap_isPrime _ _
  have le : gen G ≤ I.comap (map (algebraMap A K)) := Ideal.span_le.2 (Set.range_subset_iff.2 hG)
  have le' : ∀ ι : Fin (N - (n + 1)) → Fin q, gen (G ∘ ι) ≤ gen G := fun ι =>
    Ideal.span_mono (Set.range_comp_subset_range ι G)
  have loc : ∀ (k : Type) [Field k] (φ : A →+* k) x, subringInProof_3 (gen G) φ x → ∃ (ι : Fin (N - (n + 1)) → Fin q) (κ : _),
      eval₂ φ x (adjugateEqPerm G ι κ) ≠ 0 ∧ ∀ f ∈ I.comap (map (algebraMap A K)),
        ∃ h, eval₂ φ x h ≠ 0 ∧ h * f ∈ gen (G ∘ ι) := fun k _ φ x hx => by
    obtain ⟨ι, κ, h0⟩ := hr k φ x hx
    obtain ⟨P, q1Impl, q2Impl, q3Impl⟩ := ld k φ ι κ x hx h0
    obtain ⟨h, h1, h2⟩ := centerInvariant gb ge hM ψ ξ hξ (G ∘ ι) κ (fun t => hG _) fun e => h0 ((hz k φ x hx).2 _ e)
    refine ⟨ι, κ, h0, fun f hf => (q3Impl f).1 ?_⟩
    obtain ⟨u, u0, hu⟩ := h2 f hf
    have h3 : C u * (h * f) ∈ P := (q3Impl _).2 ⟨1, by simp, by rwa [one_mul]⟩
    refine (q1Impl.mem_or_mem ((q1Impl.mem_or_mem h3).resolve_left fun e => u0 (q2Impl u e))).resolve_left fun e => h1 ?_
    obtain ⟨g, g0Impl, hg⟩ := (q3Impl h).1 e
    exact (p3Impl.mem_or_mem (le (le' ι hg))).resolve_left fun e => g0Impl ((hz k φ x hx).2 _ e)
  refine ⟨fun k _ φ x hx => ?_, le_antisymm (fun f hf => p2 _ fun l => ?_) fun f hf l => ?_⟩
  · obtain ⟨ι, κ, h0, h1⟩ := loc k φ x hx
    choose h h2 h3 using fun j => h1 _ (hG j)
    refine ⟨ι, κ, ∏ j, h j, fun j => ?_, ?_⟩
    · rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ j), mul_assoc]
      exact Ideal.mul_mem_left _ _ (h3 j)
    · rw [eval₂_mul, eval₂_prod]
      exact mul_ne_zero (Finset.prod_ne_zero_iff.2 fun j _ => h2 j) h0
  · obtain ⟨e, he⟩ := hf l
    exact ⟨e, by simpa using Ideal.mem_comap.1 (le he)⟩
  · obtain ⟨e, he⟩ := (constantCoeffEqAdd N A (Submodule.comap (LinearMap.toSpanSingleton (AddSubmonoidSubmoduleCarrier N A) (AddSubmonoidSubmoduleCarrier N A) f) (gen G))).2.2.2.2.1 1
      (fun k _ φ x hx => by
        obtain ⟨ι, κ, -, h1⟩ := loc k φ x ⟨hx.1, fun g hg => hx.2 g (Ideal.mul_mem_right f _ hg)⟩
        obtain ⟨h, h2, h3⟩ := h1 f hf
        exact absurd (hx.2 h (le' ι h3)) h2) l
    rw [mul_one] at he
    exact ⟨e, he⟩

end ProjectiveVarieties.W.OverIndepCondition
