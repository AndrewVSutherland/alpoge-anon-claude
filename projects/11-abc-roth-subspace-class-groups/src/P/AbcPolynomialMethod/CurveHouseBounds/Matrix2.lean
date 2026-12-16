import Mathlib
import P.AbcPolynomialMethod.CurveHouseBounds.FinProdFinEquivAddCases

noncomputable section

namespace ExplicitBounds

open Polynomial

section
variable {R : Type} [CommRing R]

def explicitBounds_52 (a N : ℕ) : ℕ := (N - 1 + 1) * (a * N + 1) + (2 * N + 1) * (2 * a * N + 1)

def explicitBounds_58 (a N : ℕ) : ℕ := (N - 1 + 1) * (a * N + 1) + (N - 1 + 1) * (a * N + 1)

def matrixInProof_494 (a N : ℕ) (G : R[X][X]) :
    Matrix (Fin ((3 * N + 1) * (3 * a * N + 1))) (Fin (explicitBounds_52 a N)) R := fun o c =>
  filterRange
    (Fin.addCases (motive := fun _ => R[X][X])
      (fun isUnitComap => derivativeInProof_4 G (arithmeticPolynomial (finsuppEquivFunOnFinite (N - 1) (a * N) isUnitComap)))
      (fun padicIntDistinct => -(G * arithmeticPolynomial (finsuppEquivFunOnFinite (2 * N) (2 * a * N) padicIntDistinct))) c)
    (finsuppEquivFunOnFinite (3 * N) (3 * a * N) o)

def matrixInProof_423 (a N : ℕ) (G : R[X][X]) :
    Matrix (Fin ((2 * N + 1) * (2 * a * N + 1))) (Fin (explicitBounds_58 a N)) R := fun o c =>
  filterRange
    (Fin.addCases (motive := fun _ => R[X][X])
      (fun ofRealIdentity => arithmeticPolynomial (finsuppEquivFunOnFinite (N - 1) (a * N) ofRealIdentity) * G)
      (fun subIffAsIdeal => arithmeticPolynomial (finsuppEquivFunOnFinite (N - 1) (a * N) subIffAsIdeal) * derivative G) c)
    (finsuppEquivFunOnFinite (2 * N) (2 * a * N) o)

theorem addCasesMotive {S : Type} [CommRing S] (ψ : R[X] →+* S[X]) {m n : ℕ} (f₁ : Fin m → R[X][X])
    (f₂ : Fin n → R[X][X]) (c : Fin (m + n)) :
    (Fin.addCases (motive := fun _ => R[X][X]) f₁ f₂ c).map ψ =
      Fin.addCases (motive := fun _ => S[X][X]) (fun i => (f₁ i).map ψ) (fun i => (f₂ i).map ψ)
        c := by
  refine Fin.addCases (fun i => ?_) (fun i => ?_) c <;> simp

theorem matrixIdentity_1221 {K : Type} [CommRing K] (φ : R →+* K) (a N : ℕ) (G : R[X][X]) :
    (matrixInProof_494 a N G).map φ = matrixInProof_494 a N (G.map (mapRingHom φ)) := by
  ext o c
  simp only [Matrix.map_apply, matrixInProof_494]
  rw [← filterRangeIdentity_5]
  erw [addCasesMotive]
  simp only [mapRingHomIdentity_15, mapRingHomIdentity_13, Polynomial.map_neg, Polynomial.map_mul]

theorem matrixIdentity_866 {K : Type} [CommRing K] (φ : R →+* K) (a N : ℕ)
    (G : R[X][X]) :
    (matrixInProof_423 a N G).map φ =
      matrixInProof_423 a N (G.map (mapRingHom φ)) := by
  ext o c
  simp only [Matrix.map_apply, matrixInProof_423]
  rw [← filterRangeIdentity_5]
  erw [addCasesMotive]
  simp only [mapRingHomIdentity_13, Polynomial.map_mul, derivative_map]

theorem matrixEqFilterRange_2 (a N : ℕ) (G : R[X][X]) (v : Fin (explicitBounds_52 a N) → R)
    (o : Fin ((3 * N + 1) * (3 * a * N + 1))) :
    (matrixInProof_494 a N G).mulVec v o =
      filterRange (derivativeInProof_4 G (castAddInProof_3 (N - 1) (a * N) (2 * N) (2 * a * N) v) -
          G * natAddInProof (N - 1) (a * N) (2 * N) (2 * a * N) v)
        (finsuppEquivFunOnFinite (3 * N) (3 * a * N) o) := by
  change ∑ c : Fin ((N - 1 + 1) * (a * N + 1) + (2 * N + 1) * (2 * a * N + 1)),
    matrixInProof_494 a N G o c * v c = _
  rw [Fin.sum_univ_add]
  simp only [matrixInProof_494, Fin.addCases_left, Fin.addCases_right, castAddInProof_3, natAddInProof,
    explicitBounds_86, sumIdentity_214, Finset.mul_sum, sub_eq_add_neg, ← Finset.sum_neg_distrib,
    filterRangeIdentity, filterRangeIdentity_4, filterRangeIdentity_2, mul_left_comm G, filterRangeIdentity_3]
  congr 1 <;> refine Finset.sum_congr rfl fun k _ => by ring

theorem matrixEqFilterRange (a N : ℕ) (G : R[X][X])
    (v : Fin (explicitBounds_58 a N) → R) (o : Fin ((2 * N + 1) * (2 * a * N + 1))) :
    (matrixInProof_423 a N G).mulVec v o =
      filterRange (castAddInProof_3 (N - 1) (a * N) (N - 1) (a * N) v * G +
          natAddInProof (N - 1) (a * N) (N - 1) (a * N) v * derivative G)
        (finsuppEquivFunOnFinite (2 * N) (2 * a * N) o) := by
  change ∑ c : Fin ((N - 1 + 1) * (a * N + 1) + (N - 1 + 1) * (a * N + 1)),
    matrixInProof_423 a N G o c * v c = _
  rw [Fin.sum_univ_add]
  simp only [matrixInProof_423, Fin.addCases_left, Fin.addCases_right, castAddInProof_3,
    natAddInProof, explicitBounds_86, Finset.sum_mul, mul_assoc, filterRangeIdentity, filterRangeIdentity_4]
  congr 1 <;> refine Finset.sum_congr rfl fun k _ => ?_ <;> rw [filterRangeIdentity_3, mul_comm]

end

private theorem derivativeInProof_21 {R : Type} [CommRing R] {A T : ℕ} {u : R[X][X]}
    (h : NatDegreeCoeffCondition_5 A T u) : NatDegreeCoeffCondition_5 (A - 1) T (derivative u) :=
  ⟨(natDegree_derivative_le u).trans (Nat.sub_le_sub_right h.1 1), h.derivPowerSeries.2⟩

section
variable {K : Type} [Field K]
variable {a N : ℕ} {G : K[X][X]}

theorem derivativeInProof_26 (hG : NatDegreeCoeffCondition_5 N (a * N) G) {u w : K[X][X]}
    (hu : NatDegreeCoeffCondition_5 (N - 1) (a * N) u) (hw : NatDegreeCoeffCondition_5 (2 * N) (2 * a * N) w) :
    NatDegreeCoeffCondition_5 (3 * N) (3 * a * N) (derivativeInProof_4 G u - G * w) := by
  have hg := hG.derivPowerSeries
  have hu' : NatDegreeCoeffCondition_5 (2 * N) (2 * a * N) (derivationMvPolynomial_2 G u) :=
    ((hg.mul hu.supportMonomial_13).mono (by omega) (by ring_nf; rfl)).intermediateFieldGt
      ((hG.supportMonomial_13.mul hu.derivPowerSeries).mono (by omega) (by ring_nf; rfl))
  have hg' : NatDegreeCoeffCondition_5 (2 * N) (2 * a * N) (derivationMvPolynomial_2 G (derivative G)) :=
    ((hg.mul hg.supportMonomial_13).mono (by omega) (by ring_nf; rfl)).intermediateFieldGt
      ((hG.supportMonomial_13.mul hg.derivPowerSeries).mono (by omega) (by ring_nf; rfl))
  exact (((hg.mul hu').mono (by omega) (by ring_nf; rfl)).intermediateFieldGt
    ((hu.mul hg').mono (by omega) (by ring_nf; rfl))).intermediateFieldGt
      ((hG.mul hw).mono (by omega) (by ring_nf; rfl))

theorem derivativeInProof_17 (hG : NatDegreeCoeffCondition_5 N (a * N) G) {x y : K[X][X]}
    (hx : NatDegreeCoeffCondition_5 (N - 1) (a * N) x) (hy : NatDegreeCoeffCondition_5 (N - 1) (a * N) y) :
    NatDegreeCoeffCondition_5 (2 * N) (2 * a * N) (x * G + y * derivative G) :=
  ((hx.mul hG).mono (by omega) (by ring_nf; rfl)).add
    ((hy.mul hG.derivPowerSeries).mono (by omega) (by ring_nf; rfl))

theorem matrixIffDerivativeCondition (hG : NatDegreeCoeffCondition_5 N (a * N) G)
    (v : Fin (explicitBounds_52 a N) → K) :
    (matrixInProof_494 a N G).mulVec v = 0 ↔
      DerivativeCondition_3 G (castAddInProof_3 (N - 1) (a * N) (2 * N) (2 * a * N) v)
        (natAddInProof (N - 1) (a * N) (2 * N) (2 * a * N) v) := by
  refine ⟨fun h => sub_eq_zero.mp ?_, fun h => funext fun o => ?_⟩
  · refine pEqZero_15 (derivativeInProof_26 hG (castAddInProof_4 v)
      (natAddInProof_2 v)) fun o => ?_
    rw [← matrixEqFilterRange_2, h, Pi.zero_apply]
  · rw [matrixEqFilterRange_2, sub_eq_zero.mpr h, filterRangeEqZero, Pi.zero_apply]

theorem matrixIffCastAdd_2 (hG : NatDegreeCoeffCondition_5 N (a * N) G)
    (v : Fin (explicitBounds_58 a N) → K) :
    (matrixInProof_423 a N G).mulVec v = 0 ↔
      castAddInProof_3 (N - 1) (a * N) (N - 1) (a * N) v * G +
        natAddInProof (N - 1) (a * N) (N - 1) (a * N) v * derivative G = 0 := by
  refine ⟨fun h => ?_, fun h => funext fun o => ?_⟩
  · refine pEqZero_15 (derivativeInProof_17 hG (castAddInProof_4 v)
      (natAddInProof_2 v)) fun o => ?_
    rw [← matrixEqFilterRange, h, Pi.zero_apply]
  · rw [matrixEqFilterRange, h, filterRangeEqZero, Pi.zero_apply]

theorem rankEqN_3 {m n : ℕ} (M : Matrix (Fin m) (Fin n) K) :
    M.rank + Module.finrank K (LinearMap.ker M.mulVecLin) = n := by
  rw [Matrix.rank, LinearMap.finrank_range_add_finrank_ker, Module.finrank_fin_fun]

theorem finrankBound_85 {V : Type} [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    (p : Submodule K V) {x y : V} (hx : x ∈ p) (hy : y ∈ p) (hli : LinearIndependent K ![x, y]) :
    2 ≤ Module.finrank K p := by
  have h := Submodule.finrank_mono (Submodule.span_le.mpr (Set.range_subset_iff.mpr
    (Fin.forall_fin_two.mpr ⟨hx, hy⟩)) : Submodule.span K (Set.range ![x, y]) ≤ p)
  rwa [finrank_span_eq_card hli, Fintype.card_fin] at h

theorem oneLeFinrank_5 {V : Type} [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    (p : Submodule K V) {x : V} (hx : x ∈ p) (h0 : x ≠ 0) : 1 ≤ Module.finrank K p := by
  have h := Submodule.finrank_mono ((Submodule.span_singleton_le_iff_mem _ _).mpr hx)
  rwa [finrank_span_singleton h0] at h

end

theorem mapRingHomDerivativeCondition :
    ∀ (a N : ℕ) (R : Type) [CommRing R] (G : R[X][X]) (K : Type) [Field K] (φ : R →+* K), 1 ≤ N →
      NatDegreeCoeffCondition_5 N (a * N) (G.map (mapRingHom φ)) →
      ((∀ u w : K[X][X], NatDegreeCoeffCondition_5 (N - 1) (a * N) u → NatDegreeCoeffCondition_5 (2 * N) (2 * a * N) w →
        DerivativeCondition_3 (G.map (mapRingHom φ)) u w →
          w = 0 ∧ ∃ c : K, u = C (C c) * derivative (G.map (mapRingHom φ))) →
        explicitBounds_52 a N ≤ ((matrixInProof_494 a N G).map φ).rank + 1) ∧
      (derivative (G.map (mapRingHom φ)) ≠ 0 → ∀ u w : K[X][X], NatDegreeCoeffCondition_5 (N - 1) (a * N) u →
        NatDegreeCoeffCondition_5 (2 * N) (2 * a * N) w →
        DerivativeCondition_3 (G.map (mapRingHom φ)) u w → (w ≠ 0 ∨ ∀ c : K, u ≠ C (C c) * derivative
          (G.map (mapRingHom φ))) →
        ((matrixInProof_494 a N G).map φ).rank + 2 ≤ explicitBounds_52 a N) ∧
      ((∀ x y : K[X][X], NatDegreeCoeffCondition_5 (N - 1) (a * N) x → NatDegreeCoeffCondition_5 (N - 1) (a * N) y →
          x * G.map (mapRingHom φ) + y * derivative (G.map (mapRingHom φ)) = 0 → x = 0 ∧ y = 0) →
        explicitBounds_58 a N ≤ ((matrixInProof_423 a N G).map φ).rank) ∧
      (∀ x y : K[X][X], NatDegreeCoeffCondition_5 (N - 1) (a * N) x → NatDegreeCoeffCondition_5 (N - 1) (a * N) y →
        x * G.map (mapRingHom φ) + y * derivative (G.map (mapRingHom φ)) = 0 → (x ≠ 0 ∨ y ≠ 0) →
        ((matrixInProof_423 a N G).map φ).rank < explicitBounds_58 a N) := by
  intro a N R _ G K _ φ _ hG
  rw [matrixIdentity_1221, matrixIdentity_866]
  set H := G.map (mapRingHom φ)
  have hMapRingHomRank_2 := rankEqN_3 (matrixInProof_494 a N H)
  have hMapRingHomRank := rankEqN_3 (matrixInProof_423 a N H)
  have yEqToCols : ∀ v, v ∈ LinearMap.ker (matrixInProof_494 a N H).mulVecLin ↔
      DerivativeCondition_3 H (castAddInProof_3 (N - 1) (a * N) (2 * N) (2 * a * N) v)
        (natAddInProof (N - 1) (a * N) (2 * N) (2 * a * N) v) := fun v => by
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, matrixIffDerivativeCondition hG]
  have castRingHomIdentity_5 : ∀ v, v ∈ LinearMap.ker (matrixInProof_423 a N H).mulVecLin ↔
      castAddInProof_3 (N - 1) (a * N) (N - 1) (a * N) v * H +
        natAddInProof (N - 1) (a * N) (N - 1) (a * N) v * derivative H = 0 := fun v => by
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, matrixIffCastAdd_2 hG]
  have hg := derivativeInProof_21 hG
  set g : Fin (explicitBounds_52 a N) → K :=
    elimInProof_90 (N - 1) (a * N) (2 * N) (2 * a * N) (derivative H) 0
  have hLinearMapEqBy_4 : g ∈ LinearMap.ker (matrixInProof_494 a N H).mulVecLin := by
    refine (yEqToCols g).mpr ?_
    rw [castAddEqU _ hg, natAddEqW _ explicitBounds_80, DerivativeCondition_3,
      derivativeEqZero_2, mul_zero]
  refine ⟨fun h => ?_, fun hd u w hu hw hR hNeInProof => ?_, fun h => ?_, fun x y hx hy hxy hNeInProof => ?_⟩
  · have hle : LinearMap.ker (matrixInProof_494 a N H).mulVecLin ≤ K ∙ g := fun v hvImpl => by
      obtain ⟨hw0, c, hc⟩ := h _ _ (castAddInProof_4 v) (natAddInProof_2 v) ((yEqToCols v).mp hvImpl)
      have e := elimEqV (A := N - 1) (T := a * N) (A' := 2 * N)
        (T' := 2 * a * N) v
      rw [hc, hw0, ← mul_zero (C (C c)), ← elimIdentity_52] at e
      exact Submodule.mem_span_singleton.mpr ⟨c, e⟩
    have := (Submodule.finrank_mono hle).trans (finrank_span_le_card ({g} : Set _))
    simp only [Set.toFinset_singleton, Finset.card_singleton] at this
    omega
  · set p : Fin (explicitBounds_52 a N) → K := elimInProof_90 (N - 1) (a * N) (2 * N) (2 * a * N) u w
    have hvImpl : p ∈ LinearMap.ker (matrixInProof_494 a N H).mulVecLin :=
      (yEqToCols p).mpr (by rwa [castAddEqU _ hu, natAddEqW _ hw])
    have hli : LinearIndependent K ![p, g] := by
      refine linearIndependent_fin2.mpr ⟨fun h0 => hd ?_, fun c hc => ?_⟩
      · exact (uIdentity_20 hg explicitBounds_80 explicitBounds_80 explicitBounds_80
          (h0.trans elimEqZero_4.symm)).1
      · have huw := uIdentity_20 (hg.polynomialNatAbs c) (explicitBounds_80.polynomialNatAbs c) hu hw
          ((elimIdentity_52 c _ _).symm.trans hc)
        rcases hNeInProof with h | h
        · exact h (huw.2.symm.trans (mul_zero _))
        · exact h c huw.1.symm
    have := finrankBound_85 _ hvImpl hLinearMapEqBy_4 hli
    omega
  · have hbot : LinearMap.ker (matrixInProof_423 a N H).mulVecLin = ⊥ := by
      refine eq_bot_iff.mpr fun v hvImpl => (Submodule.mem_bot K).mpr ?_
      obtain ⟨hx0, hy0⟩ := h _ _ (castAddInProof_4 v) (natAddInProof_2 v) ((castRingHomIdentity_5 v).mp hvImpl)
      have e := elimEqV (A := N - 1) (T := a * N) (A' := N - 1)
        (T' := a * N) v
      rw [hx0, hy0, elimEqZero_4] at e
      exact e.symm
    rw [hbot, finrank_bot] at hMapRingHomRank
    omega
  · set q : Fin (explicitBounds_58 a N) → K := elimInProof_90 (N - 1) (a * N) (N - 1) (a * N) x y
    have hvImpl : q ∈ LinearMap.ker (matrixInProof_423 a N H).mulVecLin :=
      (castRingHomIdentity_5 q).mpr (by rwa [castAddEqU _ hx, natAddEqW _ hy])
    have hv0Impl : q ≠ 0 := fun h0 => by
      obtain ⟨rfl, rfl⟩ := uIdentity_20 hx hy explicitBounds_80 explicitBounds_80
        (h0.trans elimEqZero_4.symm)
      simp at hNeInProof
    have := oneLeFinrank_5 _ hvImpl hv0Impl
    omega

end ExplicitBounds
