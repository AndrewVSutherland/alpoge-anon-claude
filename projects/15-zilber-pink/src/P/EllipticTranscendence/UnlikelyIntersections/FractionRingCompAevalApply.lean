import Mathlib
import P.EllipticTranscendence.UnlikelyIntersections.PhiPiecewise
import P.EllipticTranscendence.UnlikelyIntersections.OfRealCLMAnalyticAt

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ModularOptimalSubvarieties.B

open Filter Topology MvPolynomial
open UnlikelyIntersections.Z (subringInProof_2 IooCarrier)

noncomputable section

abbrev toLexInProof (n : ℕ) : Type := (Fin n × Fin 4) ⊕ ((Fin n × Fin 4) ⊕ Unit)

def Yv {n : ℕ} (z : Fin n → subringInProof_2) (himImpl : ∀ i s, 0 < ((z i : IooCarrier → ℂ) s).im) (i : Fin n) : Fin 4 → subringInProof_2 :=
  ![subringInProof_301 (z i) (himImpl i), subringInProof_216 (z i) (himImpl i), ofRealCLMAnalyticAt_2 (z i) (himImpl i), ofRealCLMAnalyticAt_3 (z i) (himImpl i)]

def fractionRingSubring [IsDomain subringInProof_2] {n : ℕ} (z : Fin n → subringInProof_2) (himImpl : ∀ i s, 0 < ((z i : IooCarrier → ℂ) s).im)
    (inrLeValuation : Fin n → Fin 4 → ℂ) : toLexInProof n → FractionRing subringInProof_2 :=
  Sum.elim (fun p => algebraMap subringInProof_2 _ (Yv z himImpl p.1 p.2))
    (Sum.elim (fun p => algebraMap ℂ _ (inrLeValuation p.1 p.2)) fun _ => algebraMap subringInProof_2 _ ofRealCLMAnalyticAt)

def elimInr_31 {n : ℕ} (q : Option (Fin n)) : toLexInProof n := q.elim (.inr (.inr ())) fun b => .inl (b, 0)

def subringInProof_474 {n : ℕ} (z : Fin n → subringInProof_2) (himImpl : ∀ i s, 0 < ((z i : IooCarrier → ℂ) s).im) (q : Option (Fin n)) : subringInProof_2 :=
  q.elim ofRealCLMAnalyticAt fun b => subringInProof_301 (z b) (himImpl b)

theorem elimInrEqAlgebraMap [IsDomain subringInProof_2] {n : ℕ} (z : Fin n → subringInProof_2) (himImpl : ∀ i s, 0 < ((z i : IooCarrier → ℂ) s).im)
    (inrLeValuation : Fin n → Fin 4 → ℂ) (q : Option (Fin n)) :
    fractionRingSubring z himImpl inrLeValuation (elimInr_31 q) = algebraMap subringInProof_2 _ (subringInProof_474 z himImpl q) := by cases q <;> rfl

theorem subringEqElim {n : ℕ} (z : Fin n → subringInProof_2) (himImpl : ∀ i s, 0 < ((z i : IooCarrier → ℂ) s).im) (s : IooCarrier)
    (q : Option (Fin n)) : bindEqEval s (subringInProof_474 z himImpl q) = elimInProof_16 z q s := by cases q <;> rfl

theorem algebraMapEqC_6 (s : IooCarrier) (c : ℂ) : bindEqEval s (algebraMap ℂ subringInProof_2 c) = c := rfl

theorem valueNeZero_677 [IsDomain subringInProof_2] {k : IntermediateField ℚ ℂ} {E : IntermediateField k (FractionRing subringInProof_2)}
    (φ : E →ₐ[k] ℂ) {u : E} (h : (u : FractionRing subringInProof_2) ≠ 0) : φ u ≠ 0 := fun h' =>
  h (by simp [(map_eq_zero φ).1 h'])

variable [IsDomain subringInProof_2] {n : ℕ} {k : IntermediateField ℚ ℂ}

set_option maxHeartbeats 800000 in
theorem inlInProof_39 (z : Fin n → subringInProof_2) (himImpl : ∀ i s, 0 < ((z i : IooCarrier → ℂ) s).im) (inrLeValuation : Fin n → Fin 4 → ℂ)
    (D0Impl : Derivation ℂ (FractionRing subringInProof_2) (FractionRing subringInProof_2))
    (hD0 : ∀ f : subringInProof_2, ∃ g : subringInProof_2, (g : IooCarrier → ℂ) = UnlikelyIntersections.Z.vandermondeGtDet f ∧
      D0Impl (algebraMap subringInProof_2 (FractionRing subringInProof_2) f) = algebraMap subringInProof_2 (FractionRing subringInProof_2) g)
    {E : IntermediateField k (FractionRing subringInProof_2)} (φ : E →ₐ[k] ℂ) (D : Derivation k ℂ ℂ) (y' l' : toLexInProof n → E)
    (hy1 : ∀ j, (y' j : FractionRing subringInProof_2) = fractionRingSubring z himImpl inrLeValuation j)
    (hl1Impl : ∀ j, (l' j : FractionRing subringInProof_2) = D0Impl (fractionRingSubring z himImpl inrLeValuation j)) (hD : ∀ j, D (φ (y' j)) = φ (l' j))
    (s0 : IooCarrier) (i : Fin n) :
    SubalgebraInsertCondition_2 D (φ (y' (.inl (i, 0)))) (φ (y' (.inl (i, 1)))) (φ (y' (.inl (i, 2)))) (φ (y' (.inl (i, 3)))) := by
  show _ ∧ _ ∧ _ ∧ _
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [Ne, ← sub_eq_zero, ← map_pow, ← map_pow, ← map_sub]
    refine valueNeZero_677 φ ?_
    push_cast [hy1]
    exact algebraMapNeZero_16 (z i) (himImpl i) s0
  · rw [hD, hD]
    have := congrArg φ (Subtype.ext (show (l' (.inl (i, 1)) : FractionRing subringInProof_2) =
      ((l' (.inl (i, 0)) * (y' (.inl (i, 1)) ^ 2 - y' (.inl (i, 2))) : E) : FractionRing subringInProof_2) by
        push_cast [hl1Impl, hy1]; exact (algebraMapIdentity_260 D0Impl hD0 (z i) (himImpl i)).1))
    simpa only [map_mul, map_sub, map_pow] using this
  · rw [hD, hD]
    have := congrArg φ (Subtype.ext (show (l' (.inl (i, 2)) : FractionRing subringInProof_2) =
      ((l' (.inl (i, 0)) * (4 * (y' (.inl (i, 1)) * y' (.inl (i, 2)) - y' (.inl (i, 3)))) : E) :
        FractionRing subringInProof_2) by
        push_cast [hl1Impl, hy1]; exact (algebraMapIdentity_260 D0Impl hD0 (z i) (himImpl i)).2.1))
    simpa only [map_mul, map_sub, map_ofNat] using this
  · rw [hD, hD]
    have := congrArg φ (Subtype.ext (show (l' (.inl (i, 3)) : FractionRing subringInProof_2) =
      ((l' (.inl (i, 0)) * (6 * (y' (.inl (i, 1)) * y' (.inl (i, 3)) - y' (.inl (i, 2)) ^ 2)) : E) :
        FractionRing subringInProof_2) by
        push_cast [hl1Impl, hy1]; exact (algebraMapIdentity_260 D0Impl hD0 (z i) (himImpl i)).2.2))
    simpa only [map_mul, map_sub, map_ofNat, map_pow] using this

set_option synthInstance.maxHeartbeats 200000 in
theorem cIdentity_24 (z : Fin n → subringInProof_2) (himImpl : ∀ i s, 0 < ((z i : IooCarrier → ℂ) s).im) (inrLeValuation : Fin n → Fin 4 → ℂ)
    (D0Impl : Derivation ℂ (FractionRing subringInProof_2) (FractionRing subringInProof_2))
    (hkerImpl : ∀ u : FractionRing subringInProof_2, D0Impl u = 0 → ∃ c : ℂ, algebraMap ℂ (FractionRing subringInProof_2) c = u)
    {E : IntermediateField k (FractionRing subringInProof_2)} (φ : E →ₐ[k] ℂ) (D : Derivation k ℂ ℂ) (y' l' : toLexInProof n → E)
    (hl1Impl : ∀ j, (l' j : FractionRing subringInProof_2) = D0Impl (fractionRingSubring z himImpl inrLeValuation j)) (hD : ∀ j, D (φ (y' j)) = φ (l' j))
    (i : Fin n) : D (φ (y' (.inl (i, 0)))) = 0 ↔ ∃ c, ∀ s, (z i : IooCarrier → ℂ) s = c := by
  rw [hD, map_eq_zero, ← ZeroMemClass.coe_eq_zero, hl1Impl]
  show D0Impl (algebraMap subringInProof_2 (FractionRing subringInProof_2) (subringInProof_301 (z i) (himImpl i))) = 0 ↔ _
  have hκ : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := by simp [Real.pi_ne_zero]
  constructor
  · intro h
    obtain ⟨d, hd⟩ := hkerImpl _ h
    rw [IsScalarTower.algebraMap_apply ℂ subringInProof_2 (FractionRing subringInProof_2)] at hd
    have h2 := IsFractionRing.injective subringInProof_2 (FractionRing subringInProof_2) hd
    refine ⟨12 * d / (2 * Real.pi * Complex.I), fun s => ?_⟩
    have h3 := congrArg (bindEqEval s) h2
    rw [algebraMapEqC_6, subringIdentity_28] at h3
    rw [eq_div_iff hκ, h3]
    simp only [tA]
    ring
  · rintro ⟨c, hc⟩
    have e : subringInProof_301 (z i) (himImpl i) = algebraMap ℂ subringInProof_2 (2 * Real.pi * Complex.I * c / 12) := fEqG_4 fun s => by
      rw [algebraMapEqC_6, subringIdentity_28]
      simp only [tA, hc s]
    rw [e, ← IsScalarTower.algebraMap_apply, D0Impl.map_algebraMap]

theorem inrEqZero (z : Fin n → subringInProof_2) (himImpl : ∀ i s, 0 < ((z i : IooCarrier → ℂ) s).im) (inrLeValuation : Fin n → Fin 4 → ℂ)
    (D0Impl : Derivation ℂ (FractionRing subringInProof_2) (FractionRing subringInProof_2))
    {E : IntermediateField k (FractionRing subringInProof_2)} (φ : E →ₐ[k] ℂ) (D : Derivation k ℂ ℂ) (y' l' : toLexInProof n → E)
    (hl1Impl : ∀ j, (l' j : FractionRing subringInProof_2) = D0Impl (fractionRingSubring z himImpl inrLeValuation j)) (hD : ∀ j, D (φ (y' j)) = φ (l' j))
    (i : Fin n) (e : Fin 4) : D (φ (y' (.inr (.inl (i, e))))) = 0 := by
  rw [hD]
  have : l' (.inr (.inl (i, e))) = 0 := Subtype.ext (by
    rw [hl1Impl, ZeroMemClass.coe_zero]
    exact D0Impl.map_algebraMap _)
  rw [this, map_zero]

theorem inrNeInl (z : Fin n → subringInProof_2) (himImpl : ∀ i s, 0 < ((z i : IooCarrier → ℂ) s).im) (inrLeValuation : Fin n → Fin 4 → ℂ)
    {E : IntermediateField k (FractionRing subringInProof_2)} (φ : E →ₐ[k] ℂ) (y' : toLexInProof n → E)
    (hy1 : ∀ j, (y' j : FractionRing subringInProof_2) = fractionRingSubring z himImpl inrLeValuation j) (s0 : IooCarrier) (i : Fin n) (o : Option (Fin n))
    (hmo : ∀ s, inrLeValuation i 2 * elimInProof_16 z o s + inrLeValuation i 3 ≠ 0 ∧
      tA (z i) s * (inrLeValuation i 2 * elimInProof_16 z o s + inrLeValuation i 3) = inrLeValuation i 0 * elimInProof_16 z o s + inrLeValuation i 1) :
    φ (y' (.inr (.inl (i, 2)))) * φ (y' (elimInr_31 o)) + φ (y' (.inr (.inl (i, 3)))) ≠ 0 ∧
      φ (y' (.inl (i, 0))) * (φ (y' (.inr (.inl (i, 2)))) * φ (y' (elimInr_31 o)) + φ (y' (.inr (.inl (i, 3))))) =
        φ (y' (.inr (.inl (i, 0)))) * φ (y' (elimInr_31 o)) + φ (y' (.inr (.inl (i, 1)))) := by
  have hAn : subringInProof_301 (z i) (himImpl i) * (algebraMap ℂ subringInProof_2 (inrLeValuation i 2) * subringInProof_474 z himImpl o + algebraMap ℂ subringInProof_2 (inrLeValuation i 3)) =
      algebraMap ℂ subringInProof_2 (inrLeValuation i 0) * subringInProof_474 z himImpl o + algebraMap ℂ subringInProof_2 (inrLeValuation i 1) := fEqG_4 fun s => by
    simp only [map_mul, map_add, algebraMapEqC_6, subringEqElim, subringIdentity_28]
    exact (hmo s).2
  refine ⟨?_, ?_⟩
  · rw [← map_mul, ← map_add]
    refine valueNeZero_677 φ ?_
    push_cast [hy1]
    rw [elimInrEqAlgebraMap]
    show algebraMap ℂ (FractionRing subringInProof_2) (inrLeValuation i 2) * _ + algebraMap ℂ (FractionRing subringInProof_2) (inrLeValuation i 3) ≠ 0
    rw [IsScalarTower.algebraMap_apply ℂ subringInProof_2 (FractionRing subringInProof_2) (inrLeValuation i 2),
      IsScalarTower.algebraMap_apply ℂ subringInProof_2 (FractionRing subringInProof_2) (inrLeValuation i 3), ← map_mul, ← map_add]
    refine algebraMapNeZero_6 s0 ?_
    simp only [map_mul, map_add, algebraMapEqC_6, subringEqElim]
    exact (hmo s0).1
  · have := congrArg φ (Subtype.ext (show
      ((y' (.inl (i, 0)) * (y' (.inr (.inl (i, 2))) * y' (elimInr_31 o) + y' (.inr (.inl (i, 3)))) : E) : FractionRing subringInProof_2) =
      ((y' (.inr (.inl (i, 0))) * y' (elimInr_31 o) + y' (.inr (.inl (i, 1))) : E) : FractionRing subringInProof_2) by
        push_cast [hy1]
        rw [elimInrEqAlgebraMap]
        have h := congrArg (algebraMap subringInProof_2 (FractionRing subringInProof_2)) hAn
        simp only [map_mul, map_add, ← IsScalarTower.algebraMap_apply ℂ subringInProof_2 (FractionRing subringInProof_2)] at h
        exact h))
    simpa only [map_mul, map_add] using this

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 200000 in
theorem valueEqZero_605 (z : Fin n → subringInProof_2) (himImpl : ∀ i s, 0 < ((z i : IooCarrier → ℂ) s).im) (inrLeValuation : Fin n → Fin 4 → ℂ)
    (hj : ∀ i, (fun s => UnlikelyIntersections.upperHalfPlaneOfComplex ((z i : IooCarrier → ℂ) s)) ∈ subringInProof_2)
    {E : IntermediateField k (FractionRing subringInProof_2)} (φ : E →ₐ[k] ℂ) (y' : toLexInProof n → E)
    (hy1 : ∀ j, (y' j : FractionRing subringInProof_2) = fractionRingSubring z himImpl inrLeValuation j) (s0 : IooCarrier) (G : MvPolynomial (Fin n) k) :
    aeval (UnlikelyIntersections.jInvariant (fun i => φ (y' (.inl (i, 2)))) (fun i => φ (y' (.inl (i, 3))))) G = 0 ↔
      ∀ s, aeval (fun i => UnlikelyIntersections.upperHalfPlaneOfComplex ((z i : IooCarrier → ℂ) s)) G = 0 := by
  let subringInProof_514 : Fin n → subringInProof_2 := fun i => ⟨_, hj i⟩
  let algebraMapInl_3 : Fin n → E := fun i => 1728 * y' (.inl (i, 2)) ^ 3 / (y' (.inl (i, 2)) ^ 3 - y' (.inl (i, 3)) ^ 2)
  have e1 : UnlikelyIntersections.jInvariant (fun i => φ (y' (.inl (i, 2)))) (fun i => φ (y' (.inl (i, 3)))) = fun i => φ (algebraMapInl_3 i) := by
    funext i; simp only [UnlikelyIntersections.jInvariant, algebraMapInl_3, map_div₀, map_mul, map_pow, map_sub, map_ofNat]
  have e2 : (fun i => E.val (algebraMapInl_3 i)) = fun i => IsScalarTower.toAlgHom k subringInProof_2 (FractionRing subringInProof_2) (subringInProof_514 i) := by
    funext i
    show ((algebraMapInl_3 i : E) : FractionRing subringInProof_2) = algebraMap subringInProof_2 (FractionRing subringInProof_2) (subringInProof_514 i)
    simp only [algebraMapInl_3]
    push_cast [hy1]
    exact algebraMapIdentity_13 (z i) (himImpl i) s0 (subringInProof_514 i) fun s => rfl
  rw [e1, ← comp_aeval_apply, map_eq_zero, ← map_eq_zero E.val, comp_aeval_apply, e2, ← comp_aeval_apply,
    map_eq_zero_iff _ (by exact IsFractionRing.injective subringInProof_2 (FractionRing subringInProof_2))]
  exact ⟨fun h s => by
      have := congrArg ((bindEqEval s).restrictScalars k) h
      rwa [map_zero, comp_aeval_apply] at this,
    fun h => fEqG_4 fun s => by
      have := comp_aeval_apply subringInProof_514 ((bindEqEval s).restrictScalars k) G
      rw [AlgHom.restrictScalars_apply] at this
      rw [this, map_zero]
      exact h s⟩

end

end ModularOptimalSubvarieties.B
