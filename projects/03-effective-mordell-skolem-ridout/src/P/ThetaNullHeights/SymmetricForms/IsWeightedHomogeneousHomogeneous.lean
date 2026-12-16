module
public import P.ThetaNullHeights.SymmetricForms.LiftCondition2
public import P.ThetaNullHeights.SiegelMatrices.ConeCondition2
public import P.EffectiveHeightBounds.WittMinpolySplitting.NumberFieldAlgebraMapCondition

@[expose] public section

noncomputable section
namespace Arithmetic.AbelianHeights.ThetaNullHeight
open MvPolynomial Arithmetic.V.EffectiveForm NumberField Height Module Fintype

def mvPolynomialInProof_333 {σ : Type} (q : Polynomial (MvPolynomial σ ℤ)) : MvPolynomial (σ ⊕ Unit) ℤ :=
  q.eval₂ (rename Sum.inl).toRingHom (X (Sum.inr ()))

def elimInProof_145 (σ : Type) (wt : ℕ) : σ ⊕ Unit → ℕ := Sum.elim (fun _ => 1) fun _ => wt


namespace LiftCondition_20

theorem aevalEqEval_23 {σ S : Type} [CommRing S] (q : Polynomial (MvPolynomial σ ℤ)) (t : σ → S) (y : S) :
    aeval (Sum.elim t fun _ => y) (mvPolynomialInProof_333 q) = q.eval₂ (aeval (R := ℤ) t).toRingHom y := by
  rw [mvPolynomialInProof_333, ← AlgHom.coe_toRingHom, Polynomial.hom_eval₂]
  congr 1
  · ext <;> simp
  · simp

theorem pderivEqMvPolynomial_14 {σ : Type} (q : Polynomial (MvPolynomial σ ℤ)) :
    pderiv (Sum.inr ()) (mvPolynomialInProof_333 q) = mvPolynomialInProof_333 (Polynomial.derivative q) := by
  have h0 : ∀ a : MvPolynomial σ ℤ, pderiv (Sum.inr ()) (rename Sum.inl a : MvPolynomial (σ ⊕ Unit) ℤ) = 0 := by
    intro a
    induction a using MvPolynomial.induction_on with
    | C c => simp
    | add p q hp hq => simp [hp, hq]
    | mul_X p i hp => simp [hp, pderiv_X]
  induction q using Polynomial.induction_on' with
  | add p q hp hq => simp only [mvPolynomialInProof_333, Polynomial.eval₂_add, Polynomial.derivative_add, map_add] at *; rw [hp, hq]
  | monomial k a =>
    simp only [mvPolynomialInProof_333, Polynomial.eval₂_monomial, Polynomial.derivative_monomial, Derivation.leibniz,
      Derivation.leibniz_pow, h0, pderiv_X_self]
    cases k with
    | zero => simpa using h0 a
    | succ k =>
      simp [Polynomial.eval₂_monomial, h0, Polynomial.derivative_monomial]
      ring

theorem mvPolynomialRename {σ τ R : Type} [CommSemiring R] {e : σ → τ} (he : Function.Injective e)
    {w : σ → ℕ} {w' : τ → ℕ} (hw : ∀ i, w' (e i) = w i) {P : MvPolynomial σ R} {D : ℕ}
    (hP : P.IsWeightedHomogeneous w D) : (rename e P).IsWeightedHomogeneous w' D := by
  classical
  intro c hc
  rw [← MvPolynomial.mem_support_iff, support_rename_of_injective he, Finset.mem_image] at hc
  obtain ⟨c', hc', rfl⟩ := hc
  rw [← hP (MvPolynomial.mem_support_iff.1 hc')]
  simp [Finsupp.weight_apply, Finsupp.sum_mapDomain_index, hw, add_mul]

theorem mvPolynomialIsWeightedHomogeneous_7 {σ : Type} {q : Polynomial (MvPolynomial σ ℤ)} {wt D : ℕ}
    (hq : ∀ i, q.coeff i = 0 ∨ ∃ d, d + i * wt = D ∧ (q.coeff i).IsHomogeneous d) :
    (mvPolynomialInProof_333 q).IsWeightedHomogeneous (elimInProof_145 σ wt) D := by
  rw [mvPolynomialInProof_333, Polynomial.eval₂_eq_sum_range]
  refine IsWeightedHomogeneous.sum _ _ _ fun i _ => ?_
  rcases hq i with h | ⟨d, hd, h⟩
  · simp [h, isWeightedHomogeneous_zero]
  · rw [← hd]
    refine (mvPolynomialRename Sum.inl_injective (w' := elimInProof_145 σ wt) (fun _ => rfl) h).mul ?_
    have := (isWeightedHomogeneous_X (R := ℤ) (elimInProof_145 σ wt) (Sum.inr ())).pow i
    simpa [elimInProof_145, mul_comm] using this

theorem weightedHomogeneousComponentMem_4 {σ : Type} {w : σ → ℕ} {F : MvPolynomial σ ℤ} {D : ℕ}
    (hF : F.IsWeightedHomogeneous w D) {G : MvPolynomial σ ℤ} (hG : G ∈ Ideal.span {F}) (m : ℕ) :
    weightedHomogeneousComponent w m G ∈ Ideal.span {F} := by
  classical
  obtain ⟨H, rfl⟩ := Ideal.mem_span_singleton'.1 hG
  clear hG
  induction H using MvPolynomial.induction_on' with
  | monomial d c =>
    have h := (isWeightedHomogeneous_monomial w d c rfl).mul hF
    rw [weightedHomogeneousComponent_of_mem ((mem_weightedHomogeneousSubmodule _ _ _ _).2 h)]
    split_ifs
    · exact Ideal.mul_mem_left _ _ (Ideal.subset_span rfl)
    · exact zero_mem _
  | add p q hp hq => rw [add_mul, map_add]; exact add_mem hp hq

end LiftCondition_20

variable {ι α β γ K : Type} [Fintype α] [Fintype β] [Fintype γ] [Field K] [CharZero K]

namespace LiftCondition_20
variable {s ρ n : ℕ} {w : ι → K} {θ : α → ι} {u : β → ι} {v : γ → ι} (π : PolynomialMvPolynomialNumRelData s ρ w θ u v n)

theorem mvPolynomialIsWeightedHomogeneous_8 :
    (mvPolynomialInProof_333 π.F).IsWeightedHomogeneous (elimInProof_145 _ π.wt) (π.F.natDegree * π.wt) := by
  refine mvPolynomialIsWeightedHomogeneous_7 fun i => ?_
  by_cases hi : i ≤ π.F.natDegree
  · exact Or.inr ⟨_, by rw [← add_mul, Nat.sub_add_cancel hi], π.homogeneous.2.1 i hi⟩
  · exact Or.inl (Polynomial.coeff_eq_zero_of_natDegree_lt (by omega))

theorem mvPolynomialPolynomial_20 :
    (mvPolynomialInProof_333 (Polynomial.derivative π.F)).IsWeightedHomogeneous (elimInProof_145 _ π.wt)
      ((π.F.natDegree - 1) * π.wt) := by
  refine mvPolynomialIsWeightedHomogeneous_7 fun i => ?_
  rw [Polynomial.coeff_derivative]
  by_cases hi : i + 1 ≤ π.F.natDegree
  · refine Or.inr ⟨(π.F.natDegree - (i + 1)) * π.wt, by rw [← add_mul]; congr 1; omega, ?_⟩
    have hc : ((i : MvPolynomial (Fin (n + 2)) ℤ) + 1).IsHomogeneous 0 := by
      simpa using isHomogeneous_C (Fin (n + 2)) ((i : ℤ) + 1)
    simpa using (π.homogeneous.2.1 (i + 1) hi).mul hc
  · left
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), zero_mul]

theorem mvPolynomialNum (k : ι) :
    (mvPolynomialInProof_333 (π.num (some k))).IsWeightedHomogeneous (elimInProof_145 _ π.wt) π.Δ.totalDegree := by
  simpa using mvPolynomialIsWeightedHomogeneous_7 (π.homogeneous.2.2 (some k))

end LiftCondition_20

open LiftCondition_20

def PolynomialMvPolynomialNumRelData.coneImpl {s ρ n : ℕ} {w : ι → K} {θ : α → ι} {u : β → ι} {v : γ → ι}
    (π : PolynomialMvPolynomialNumRelData s ρ w θ u v n) (m : ℕ) : Cone where
  θ := Fin (n + 2)
  η := Unit
  Φ := γ × α
  A := Unit
  wt := fun _ => π.wt
  I := Ideal.span {mvPolynomialInProof_333 π.F}
  submoduleIdentity := fun _ hG m => weightedHomogeneousComponentMem_4 (mvPolynomialIsWeightedHomogeneous_8 π) hG m
  integral := fun y => ⟨π.F, π.monic.1, by cases y; exact Ideal.subset_span rfl⟩
  k₁ := 2 * m * π.Δ.totalDegree
  W := fun f : γ × α => (mvPolynomialInProof_333 (π.num (some (v f.1))) * mvPolynomialInProof_333 (π.num (some (θ f.2)))) ^ m
  hIsWeightedHomogeneousGt := fun f => by
    have := ((mvPolynomialNum π (v f.1)).mul (mvPolynomialNum π (θ f.2))).pow m
    rw [show 2 * m * π.Δ.totalDegree = m • (π.Δ.totalDegree + π.Δ.totalDegree) by rw [smul_eq_mul]; ring]
    exact this
  bound := fun _ => {Sum.inr ()}
  eqn := fun _ _ => mvPolynomialInProof_333 π.F
  etaleCoordinatesElimMem := fun _ _ => Ideal.subset_span rfl
  Δ := fun _ => rename Sum.inl π.Δ * mvPolynomialInProof_333 (Polynomial.derivative π.F)
  hIsWeightedHomogeneousGt_2 := fun _ =>
    ⟨_, (mvPolynomialRename Sum.inl_injective (w' := elimInProof_145 _ π.wt) (fun _ => rfl)
      π.homogeneous.1).mul (mvPolynomialPolynomial_20 π)⟩
  hMatrixDivisibility := fun _ => by
    refine (dvd_of_eq ?_).trans (dvd_mul_left _ _)
    rw [Matrix.det_eq_elem_of_card_eq_one (by simp) ⟨Sum.inr (), Finset.mem_singleton_self _⟩]
    exact pderivEqMvPolynomial_14 π.F
  span := fun _ _ hG => Ideal.mul_mem_left _ _ (Ideal.span_mono
    (by rintro _ rfl; exact ⟨⟨Sum.inr (), Finset.mem_singleton_self _⟩, rfl⟩) hG)

def liftCondition_94 (s m c : ℕ) : ℕ := c + 2 ^ ((m + 1) * (3 * s + 3) ^ 2)

def CharZeroCardCondition_4 : Prop := ∀ (ι α β γ K : Type) [Fintype α] [Fintype β] [Fintype γ] [Field K] [CharZero K]
  (s ρ n m N : ℕ) (w : ι → K) (θ : α → ι) (u : β → ι) (v : γ → ι) (π : PolynomialMvPolynomialNumRelData s ρ w θ u v n),
  liftCondition_94 s m (card γ * card α) ≤ N → (π.coneImpl m).CardEqnCondition N

def CharZeroConeCondition : Prop := ∀ (ι α β γ K : Type) [Fintype α] [Fintype β] [Fintype γ] [Field K] [CharZero K]
  (s ρ b n m p₀ : ℕ) (w : ι → K) (θ : α → ι) (u : β → ι) (v : γ → ι) (π : PolynomialMvPolynomialNumRelData s ρ w θ u v n),
  (∃ a, w (θ a) = 1) → 0 < m → π.SubgroupCoreConditionCondition b p₀ →
    (π.coneImpl m).PrimeSubfieldCondition_5 1 m (b * m + (π.F.natDegree - 1) * π.wt)
      fun _ => p₀ + b * m + π.F.natDegree * π.wt

def OffMvPolynomialCondition : Prop := ∀ (G : ℕ → ℕ) (E : FieldCharZeroCharZeroQuotData) (s s' : ℕ) (ι : Type) [Fintype ι] (w : ι → E.K)
  (T : E.τ → ι) (off : MvPolynomial ι ℤ) (F : Type) [Field F] (x : ι → F), ValuationCondition G → EffectiveAlgebra.PairFilterLogUpdateCommData G →
  E.FamImpl s w → w ∘ T = E.y → Bounded s' off → aeval w off ≠ 0 → Specialises w x → aeval x off = 0 →
    Exceptional (G^[3] (s + s')) (x ∘ T)

def NumberFieldCondition_31 : Prop := ∀ (F : Type) [Field F] [NumberField F] (ι α β γ : Type) [Fintype α] [Fintype β]
  [Fintype γ] (r ρ s₀ m : ℕ) (x : ι → F) (θ : α → ι) (u : β → ι) (v : γ → ι) (t : Fin r → F)
  (ℓ : Fin r → β × α × α → ℤ) (D : F) (ε C : ℝ), D ≠ 0 → (∃ a, x (θ a) ≠ 0) → x ∘ u ≠ 0 → x ∘ v ≠ 0 → 0 < m →
  0 ≤ ε → ε * (ρ + 1) ≤ 1 → 0 ≤ C → (∀ j q, (ℓ j q).natAbs ≤ s₀) →
  (∀ j, t j = ∑ q, (ℓ j q : F) * (x (u q.1) * x (θ q.2.1) ^ ρ * x (θ q.2.2))) →
  logHeight (fun f : γ × α => (D * x (v f.1) * (D * x (θ f.2))) ^ m) / finrank ℚ F ≤
      (m + ε) * logHeight t / finrank ℚ F + (Real.log |(discr F : ℝ)| / finrank ℚ F + C) →
    logHeight (x ∘ v) ≤ logHeight (x ∘ u) + ρ * logHeight (x ∘ θ) +
      (logHeight (x ∘ u) + logHeight (x ∘ θ) + Real.log |(discr F : ℝ)|) / m +
        finrank ℚ F * (C + 2 * Real.log (card (β × α × α)) + 2 * Real.log (s₀ + 1))

end Arithmetic.AbelianHeights.ThetaNullHeight
