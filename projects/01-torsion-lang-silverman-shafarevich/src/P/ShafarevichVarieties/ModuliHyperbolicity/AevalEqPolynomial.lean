import P.ShafarevichVarieties.NonIsotrivialFamilies.Tangent
set_option autoImplicit false

noncomputable section
open MvPolynomial Filter Topology

namespace SmoothHypersurfaces.Hodge
namespace CardBallCondition
variable {n : ℕ}

theorem coeffIdentity (p q : addSubmonoidInProof n) (α : Fin n →₀ ℕ) : (p + q).coeff α = p.coeff α + q.coeff α := by simp

theorem ackMembership (G : addSubmonoidInProof n) : subst 1 G = G := by
  have : (fun i => ∑ j, C ((1 : Matrix (Fin n) (Fin n) ℂ) i j) * X j : Fin n → addSubmonoidInProof n) = X := funext fun i => by
    rw [Finset.sum_eq_single i (fun j _ h => by rw [Matrix.one_apply_ne h.symm, map_zero, zero_mul]) (by simp), Matrix.one_apply_eq, map_one, one_mul]
  rw [subst, this, aeval_X_left_apply]

theorem contDiffAtEqFderiv_2 {A B : Type} [CommRing A] [CommRing B] (φ : A →+* B) (g : Matrix (Fin n) (Fin n) A) (F : MvPolynomial (Fin n) A) :
    MvPolynomial.map φ (subst g F) = subst (g.map φ) (MvPolynomial.map φ F) := by
  unfold subst
  induction F using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p i hp => simp only [map_mul, hp, aeval_X, map_X, map_sum, map_C, Matrix.map_apply]

theorem starRingEndEqPadicAlgCl (G : addSubmonoidInProof n) (α : Fin n →₀ ℕ) : ∃ Q : MvPolynomial (Fin n × Fin n) ℂ, ∀ g : Matrix (Fin n) (Fin n) ℂ,
    (subst g G).coeff α = eval (fun p => g p.1 p.2) Q := by
  refine ⟨(subst (Matrix.of fun i j => X (i, j)) (MvPolynomial.map C G)).coeff α, fun g => ?_⟩
  have e := contDiffAtEqFderiv_2 (eval fun p : Fin n × Fin n => g p.1 p.2) (Matrix.of fun i j => X (i, j)) (MvPolynomial.map C G)
  have e1 : (Matrix.of fun i j => (X (i, j) : MvPolynomial (Fin n × Fin n) ℂ)).map (eval fun p => g p.1 p.2) = g := by
    ext i j
    simp
  have e2 : (eval fun p : Fin n × Fin n => g p.1 p.2).comp C = RingHom.id ℂ := RingHom.ext fun a => eval_C a
  rw [← coeff_map, e, e1, MvPolynomial.map_map, e2, MvPolynomial.map_id]

theorem powerSeriesExpand (L : addSubmonoidInProof n →ₗ[ℂ] addSubmonoidInProof n) {s : Finset (Fin n →₀ ℕ)} {F : addSubmonoidInProof n} (h : F = ∑ β ∈ s, F.coeff β • monomial β (1 : ℂ)) (α : Fin n →₀ ℕ) :
    (L F).coeff α = ∑ β ∈ s, F.coeff β * (L (monomial β 1)).coeff α := by
  conv_lhs => rw [h]
  simp only [map_sum, map_smul, coeff_sum, coeff_smul, smul_eq_mul]

theorem coeffIdentity_71 (g : Matrix (Fin n) (Fin n) ℂ) {s : Finset (Fin n →₀ ℕ)} {F : addSubmonoidInProof n} (h : F = ∑ β ∈ s, F.coeff β • monomial β (1 : ℂ)) (α : Fin n →₀ ℕ) :
    (subst g F).coeff α = ∑ β ∈ s, F.coeff β * (subst g (monomial β 1)).coeff α :=
  powerSeriesExpand (aeval fun i => ∑ j, C (g i j) * X j : addSubmonoidInProof n →ₐ[ℂ] addSubmonoidInProof n).toLinearMap h α

theorem addGt_166 {Φ Ψ : ℂ → addSubmonoidInProof n} {ξ ζ : addSubmonoidInProof n} {t₀ : ℂ} (h : HasDerivAtCoeffCondition Φ ξ t₀) (h' : HasDerivAtCoeffCondition Ψ ζ t₀) :
    HasDerivAtCoeffCondition (fun t => Φ t * Ψ t) (ξ * Ψ t₀ + Φ t₀ * ζ) t₀ := by
  intro α
  simp only [coeffIdentity, coeff_mul, ← Finset.sum_add_distrib]
  exact HasDerivAt.fun_sum fun p _ => (h p.1).mul (h' p.2)

theorem elimGt (Y : Matrix (Fin n) (Fin n) ℂ) (t₀ : ℂ) (G : addSubmonoidInProof n) :
    HasDerivAtCoeffCondition (fun t => subst (1 + (t - t₀) • Y) G) (∑ i, ∑ j, Y i j • (X j * pderiv i G)) t₀ := by
  have one : ∀ G : addSubmonoidInProof n, subst (1 + (t₀ - t₀) • Y) G = G := fun G => by
    rw [sub_self, zero_smul, add_zero, CardBallCondition.ackMembership]
  induction G using MvPolynomial.induction_on with
  | C a =>
    intro α
    simpa [subst] using hasDerivAt_const t₀ ((C a : addSubmonoidInProof n).coeff α)
  | add p q hp hq =>
    intro α
    have := (hp α).add (hq α)
    simp only [subst, map_add (aeval _), map_add (pderiv _), mul_add, smul_add, Finset.sum_add_distrib, coeffIdentity] at this ⊢
    exact this
  | mul_X p i hp =>
    have hx : HasDerivAtCoeffCondition (fun t => subst (1 + (t - t₀) • Y) (X i : addSubmonoidInProof n)) (∑ j, Y i j • X j) t₀ := by
      intro α
      simp only [subst, aeval_X, coeff_sum, coeff_C_mul, coeff_smul, smul_eq_mul, Matrix.add_apply, Matrix.smul_apply]
      refine HasDerivAt.fun_sum fun j _ => ?_
      simpa using ((((hasDerivAt_id t₀).sub_const t₀).mul_const (Y i j)).const_add ((1 : Matrix (Fin n) (Fin n) ℂ) i j)).mul_const ((X j : addSubmonoidInProof n).coeff α)
    have := addGt_166 hp hx
    simp only [one] at this
    convert this using 1
    · exact funext fun t => map_mul (aeval _) _ _
    · simp only [pderiv_mul, mul_add, smul_add, Finset.sum_add_distrib, Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_assoc, mul_smul_comm]
      congr 1
      rw [Finset.sum_eq_single i (fun k _ hk => by simp [pderiv_X_of_ne hk.symm]) (by simp)]
      simp [mul_comm]

variable {s : Finset (Fin n →₀ ℕ)} {d : ℕ} (hs : ∀ F : addSubmonoidInProof n, F.IsHomogeneous d → F = ∑ β ∈ s, F.coeff β • monomial β (1 : ℂ))
include hs
theorem analyticAtGtPolynomial {g : ℂ → Matrix (Fin n) (Fin n) ℂ} {Φ : ℂ → addSubmonoidInProof n} {t₀ : ℂ} (hg : ∀ i j, AnalyticAt ℂ (fun t => g t i j) t₀) (h : ValuationSubringAbsoluteValueData d Φ t₀) (α : Fin n →₀ ℕ) :
    AnalyticAt ℂ (fun t => (subst (g t) (Φ t)).coeff α) t₀ := by
  choose Q hQ using starRingEndEqPadicAlgCl (n := n)
  refine AnalyticAt.congr ?_ (h.2.mono fun t a => (coeffIdentity_71 (g t) (hs _ a) α).symm)
  refine Finset.analyticAt_fun_sum _ fun β _ => (h.1 β).mul ?_
  simp only [hQ]
  exact AnalyticAt.aeval_mvPolynomial (f := fun t (p : Fin n × Fin n) => g t p.1 p.2) (fun p => hg p.1 p.2) _

theorem mvPolynomialIffHyperfilter {T : Type} {l : Filter T} {g : T → Matrix (Fin n) (Fin n) ℂ} {g₀ : Matrix (Fin n) (Fin n) ℂ} {Φ : T → addSubmonoidInProof n} {F : addSubmonoidInProof n} (hg : Tendsto g l (𝓝 g₀))
    (h : IsHomogeneousTendstoCondition d l Φ F) (α : Fin n →₀ ℕ) : Tendsto (fun t => (subst (g t) (Φ t)).coeff α) l (𝓝 ((subst g₀ F).coeff α)) := by
  choose Q hQ using starRingEndEqPadicAlgCl (n := n)
  refine Tendsto.congr' (h.2.1.mono fun t a => (coeffIdentity_71 (g t) (hs _ a) α).symm) ?_
  rw [coeffIdentity_71 g₀ (hs _ h.1) α]
  refine tendsto_finsetSum _ fun β _ => (h.2.2 β).mul ?_
  simp only [hQ]
  exact ((MvPolynomial.continuous_eval _).tendsto _).comp (tendsto_pi_nhds.2 fun p => tendsto_pi_nhds.1 (tendsto_pi_nhds.1 hg p.1) p.2)

theorem aevalEqPolynomial (g Y : Matrix (Fin n) (Fin n) ℂ) {Φ : ℂ → addSubmonoidInProof n} {η : addSubmonoidInProof n} {t₀ : ℂ} (h : ValuationSubringAbsoluteValueData d Φ t₀) (v : HasDerivAtCoeffCondition Φ η t₀) (hη : η.IsHomogeneous d) :
    HasDerivAtCoeffCondition (fun t => subst g (Φ t)) (subst g η) t₀ ∧
    HasDerivAtCoeffCondition (fun t => subst (1 + (t - t₀) • Y) (Φ t)) (η + ∑ i, ∑ j, Y i j • (X j * pderiv i (Φ t₀))) t₀ := by
  refine ⟨fun α => ?_, fun α => ?_⟩
  · rw [coeffIdentity_71 g (hs _ hη) α]
    exact (HasDerivAt.fun_sum fun β _ => (v β).mul_const _).congr_of_eventuallyEq (h.2.mono fun t a => coeffIdentity_71 g (hs _ a) α)
  · have e1 := coeffIdentity_71 (1 + (t₀ - t₀) • Y) (hs _ hη) α
    have e2 := powerSeriesExpand (∑ i, ∑ j, Y i j • (LinearMap.mulLeft ℂ (X j : addSubmonoidInProof n) ∘ₗ (pderiv i : Derivation ℂ (addSubmonoidInProof n) (addSubmonoidInProof n)).toLinearMap)) (hs _ h.2.self_of_nhds) α
    simp only [LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.comp_apply, LinearMap.mulLeft_apply, Derivation.coeFn_coe] at e2
    have e3Impl : subst (1 + (t₀ - t₀) • Y) η = η := by rw [sub_self, zero_smul, add_zero, CardBallCondition.ackMembership]
    rw [e3Impl] at e1
    rw [coeffIdentity, e1, e2, ← Finset.sum_add_distrib]
    exact (HasDerivAt.fun_sum fun β _ => (v β).mul (elimGt Y t₀ (monomial β 1) α)).congr_of_eventuallyEq (h.2.mono fun t a => coeffIdentity_71 _ (hs _ a) α)
end CardBallCondition
end SmoothHypersurfaces.Hodge
