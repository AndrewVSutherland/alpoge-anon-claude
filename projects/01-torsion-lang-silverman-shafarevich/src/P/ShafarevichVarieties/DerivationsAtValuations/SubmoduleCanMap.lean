import P.ShafarevichVarieties.DerivationsAtValuations.RingsPatchesGlobalData
import P.ShafarevichVarieties.DerivationsAtValuations.Hom
import P.ShafarevichVarieties.DerivationsAtValuations.RangeEqIdeal2

set_option autoImplicit false

noncomputable section

open MvPolynomial SmoothHypersurfaces
open Filter hiding map

namespace ProjectiveVarieties

theorem submoduleCanMap_2 : CramerGeneratesSolutionsGlobalData → CharZeroIsDomainCondition → CharZeroTrdegCondition_3 → DerivationIsHomogeneousCondition → IsLocalRingIsHomogeneousCondition → CharZeroIntermediateFieldCondition_19 → ProjectiveVarietiesCondition_31 := by
  intro o isUnitEqMul co cc submoduleInProof_54 submoduleInProof_2 k E L J _ _ _ _ _ _ _ _ _ N n d a b e r m p κ τ δ y A G G₀ γ γ₀ l₀ S₀ x D ω ha hb _ hG hγ hom can g
  classical
  haveI : CharZero k := (algebraMap k ℂ).charZero
  haveI : CharZero E := charZero_of_injective_algebraMap (algebraMap k E).injective
  have aEqB_15 : IsHomogeneousEvalCondition n a b e (gen G) γ := by
    have := ((o.sat N A (gen G₀)).2.2.2.2.2.2 E (A.val : A →+* E)).2.2.1 n a b e γ₀ can
    rw [← ((o.gen N A J G₀).2.2.2 E _).1, hG] at this
    have e : γ = fun l S => map (A.val : A →+* E) (γ₀ l S) := _root_.funext fun l => _root_.funext fun S => (hγ l S).symm
    rw [e]
    exact this
  have kill : ∀ u c, D (.inr u) (algebraMap E L c) = 0 := fun u c => by
    rw [((o.smoothHypersurfaces k L).2.2 E).2 p τ δ hb.basis hb.dual]
    refine Finset.sum_eq_zero fun i _ => ?_
    have : D (.inr u) (algebraMap E L (τ i)) = 0 := (g.dual (.inr u) (.inl i)).trans (if_neg Sum.inr_ne_inl)
    rw [this, mul_zero]
  have dual : ∀ u v : Fin r × Fin n, D (.inr u) (x v.1 (S₀ v.2)) = if u = v then 1 else 0 := fun u v =>
    (g.dual (.inr u) (.inr v)).trans (if_congr Sum.inr_injective.eq_iff rfl rfl)
  have ch := fun i => cc N n a b e d k E L J (algebraMap E L) G γ l₀ S₀ (x i) (fun j => D (.inr (i, j))) hom aEqB_15
    (g.on i).1 (g.on i).2 (fun j c => kill _ c) fun j j' => (dual (i, j) (i, j')).trans (if_congr (by simp) rfl rfl)
  have off : ∀ (u : Fin r × Fin n) i j, u.1 ≠ i → D (.inr u) (x i j) = 0 := fun u i j h =>
    (ch i).2.1 _ (kill u) (fun j' => (dual u (i, j')).trans (if_neg fun q => h (congrArg Prod.fst q))) j
  obtain ⟨N', z, hz⟩ := submoduleInProof_2 N r E L x g.fg fun i => (g.on i).1.1
  have tr : Algebra.trdeg E L = (r * n : ℕ) := by
    rw [← g.basis.cardinalMk_eq_trdeg]
    simp
  obtain ⟨d', q', G', evalEqZero_3, genIdentity⟩ := co N' (r * n) E L z tr fun c => ⟨(hz c).1, (hz c).2.1, (hz c).2.2.1⟩
  choose l hAlgebraMapNeZero hl using fun c => (hz c).2.2.2
  choose e₀ subringInProof_4 hF hχ using fun c => BlockDiagonalApplyLiftOfRightTheory.evalEqPow (gen G') z (fun f k h => (genIdentity.2 f k h).2) c (hz c).1 (subalgebraInProof_72 E z c) rfl
  obtain ⟨x', hx'⟩ : ∃ x' : Fin (N' + 1) → Fin r → Fin N → L, ∀ c i, x' c i = (x i (l c i))⁻¹ • x i := ⟨_, fun _ _ => rfl⟩
  have rangeMeasure : ∀ c i j, x' c i j = x i j / x i (l c i) := fun c i j => by
    rw [hx', Pi.smul_apply, smul_eq_mul, div_eq_inv_mul]
  have x1 : ∀ c i, x' c i (l c i) = 1 := fun c i => (rangeMeasure _ _ _).trans (div_self (hAlgebraMapNeZero c i))
  have valuationBound : ∀ c i j, x' c i j ∈ subalgebraInProof_72 E z c := fun c i j => (rangeMeasure c i j).symm ▸ hl c i j
  obtain ⟨ξ, hξ⟩ : ∃ ξ : ∀ c, Fin r → Fin N → subalgebraInProof_72 E z c, ∀ c i, (fun j => (ξ c i j : L)) = x' c i :=
    ⟨fun c i j => ⟨_, valuationBound c i j⟩, fun _ _ => rfl⟩
  have hIsHomogeneousEqEventuallyAll : ∀ c i (f : AddSubmonoidSubmoduleCarrier N E), ((aeval (ξ c i) f : subalgebraInProof_72 E z c) : L) = aeval (x' c i) f := fun c i f => by
    rw [BlockDiagonalApplyLiftOfRightTheory.polynomialIdentity_6, hξ]
  obtain ⟨Γ, hΓ⟩ : ∃ Γ : Fin (N' + 1) → (Fin r → Fin n → Fin N) → L, ∀ c S,
    Γ c S = ∏ i, aeval (x' c i) (gam γ (l c i) (S i)) := ⟨_, fun _ _ => rfl⟩
  obtain ⟨Δ, hΔ⟩ : ∃ Δ : Fin (N' + 1) → (Fin r → Fin n → Fin N) → L, ∀ c S,
    Δ c S = (Matrix.of fun u v : Fin r × Fin n => D (.inr u) (x' c v.1 (S v.1 v.2))).det := ⟨_, fun _ _ => rfl⟩
  have key : ∀ c S, Γ c S = (∏ i, aeval (x i) (gam γ l₀ S₀) / x i (l c i) ^ b) * Δ c S ^ a := fun c S => by
    rw [hΓ, hΔ, BlockDiagonalApplyLiftOfRightTheory.elimEqMatrix _ fun u v h => by
      rw [Matrix.of_apply, rangeMeasure, Derivation.leibniz_div, off u _ _ h, off u _ _ h, smul_zero, smul_zero, sub_zero, smul_zero],
      ← Finset.prod_pow, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    have h := (ch i).2.2 (l c i) (S i) (hAlgebraMapNeZero c i)
    rw [← hx', ← aeval_def, ← aeval_def] at h
    rw [div_mul_eq_mul_div, eq_div_iff (pow_ne_zero _ (hAlgebraMapNeZero c i)), h]
    simp only [Matrix.of_apply, rangeMeasure]
  have hAevalGt : ∀ c S, Γ c S ≠ 0 → Δ c S ≠ 0 := fun c S h q => h (by rw [key, q, zero_pow ha.ne', mul_zero])
  have gLePow : ∀ c S, Γ c S ≠ 0 → (ω / Δ c S) ^ a * Γ c S = ω ^ a * ∏ i, aeval (x i) (gam γ l₀ S₀) / x i (l c i) ^ b :=
    fun c S h => by
      rw [key c S, div_pow, mul_comm _ (Δ c S ^ a), ← mul_assoc, div_mul_cancel₀ _ (pow_ne_zero _ (hAevalGt c S h))]
  have hSubalgebraIdentity_57 : ∀ c S, Γ c S ∈ subalgebraInProof_72 E z c := fun c S => by
    rw [hΓ]
    exact prod_mem fun i _ => hIsHomogeneousEqEventuallyAll c i _ ▸ Subtype.prop _
  have mU : ∀ c S, Γ c S ≠ 0 → ω / Δ c S * Γ c S ∈ subalgebraInProof_72 E z c := fun c S h => by
    haveI := (hz c).2.1
    haveI := (hz c).2.2.1
    haveI := isUnitEqMul E (subalgebraInProof_72 E z c)
    refine BlockDiagonalApplyLiftOfRightTheory.tMemB _ ha fun O hO => ?_
    rw [mul_pow, ← mul_pow_sub_one ha.ne' (Γ c S), ← mul_assoc, gLePow c S h]
    refine mul_mem (g.int O (l c) (fun s => ?_) (fun i => hO _ (algebraMap_mem _ _)) fun i => ⟨hAlgebraMapNeZero c i, fun j => hO _ (hl c i j)⟩)
      (pow_mem (hO _ (hSubalgebraIdentity_57 c S)) _)
    rw [IsScalarTower.algebraMap_apply k E L]
    exact hO _ (algebraMap_mem _ _)
  obtain ⟨q, c, S, ne, all⟩ := BlockDiagonalApplyLiftOfRightTheory.sumLePow_3 fun c S => Γ c S ≠ 0
  obtain ⟨e', e0, he⟩ : ∃ e' : ℕ, 0 < e' ∧ ∀ β, e₀ (c β) (Γ (c β) (S β)) ≤ e' ∧ e₀ (c β) (ω / Δ (c β) (S β) * Γ (c β) (S β)) ≤ e' ∧
      ∀ i j, e₀ (c β) (x' (c β) i j * Γ (c β) (S β)) ≤ e' :=
    ((eventually_gt_atTop 0).and (eventually_all.2 fun β => (eventually_ge_atTop _).and ((eventually_ge_atTop _).and
      (eventually_all.2 fun i => eventually_all.2 fun j => eventually_ge_atTop _)))).exists
  obtain ⟨P, polynomialMvPolynomial_6, ComapIdentityIsGaloisCondition, hGenData⟩ : ∃ P : GenData ⟨N, n, d, N' + 1, d', r, q, e', fun β => l (c β), S⟩ E,
      (∀ β : Fin q, P.h β = subringInProof_4 (c β) (Γ (c β) (S β)) e') ∧ (∀ β : Fin q, P.u β = subringInProof_4 (c β) (ω / Δ (c β) (S β) * Γ (c β) (S β)) e') ∧
        ∀ (β : Fin q) (i : Fin r) (j : Fin N), P.ψ β i j = subringInProof_4 (c β) (x' (c β) i j * Γ (c β) (S β)) e' :=
    ⟨⟨_, _, _⟩, fun _ => rfl, fun _ => rfl, fun _ _ _ => rfl⟩
  have hh : ∀ β : Fin q, (P.h β).IsHomogeneous e' ∧ aeval z (P.h β) = z (c β) ^ e' * Γ (c β) (S β) := fun β =>
    (polynomialMvPolynomial_6 β).symm ▸ hF _ _ (hSubalgebraIdentity_57 _ _) e' (he β).1
  have hu : ∀ β : Fin q, (P.u β).IsHomogeneous e' ∧ aeval z (P.u β) = z (c β) ^ e' * (ω / Δ (c β) (S β) * Γ (c β) (S β)) := fun β =>
    (ComapIdentityIsGaloisCondition β).symm ▸ hF _ _ (mU _ _ (ne β)) e' (he β).2.1
  have hψ : ∀ (β : Fin q) (i : Fin r) (j : Fin N), (P.ψ β i j).IsHomogeneous e' ∧
      aeval z (P.ψ β i j) = z (c β) ^ e' * (x' (c β) i j * Γ (c β) (S β)) := fun β i j =>
    (hGenData β i j).symm ▸ hF _ _ (mul_mem (valuationBound _ i j) (hSubalgebraIdentity_57 _ _)) e' ((he β).2.2 i j)
  have h0 : ∀ β : Fin q, z (c β) ^ e' * Γ (c β) (S β) ≠ 0 := fun β => mul_ne_zero (pow_ne_zero _ (hz _).1) (ne β)
  have pt : ∀ (β : Fin q) (i : Fin r), P.mvPolynomialEqAeval (algebraMap E L) β z i = x' (c β) i := fun β i => _root_.funext fun j => by
    change aeval z (P.ψ β i j) / aeval z (P.h β) = _
    rw [(hψ β i j).2, (hh β).2, mul_left_comm, mul_div_cancel_right₀ _ (h0 β)]
  have isHomogeneousEqEval : ∀ β : Fin q, aeval z (P.u β) / aeval z (P.h β) = ω / Δ (c β) (S β) := fun β => by
    rw [(hu β).2, (hh β).2, mul_left_comm, mul_div_cancel_right₀ _ (h0 β)]
  haveI := (hz 0).2.1
  refine ⟨N' + 1, d', q, e', q', fun β => l (c β), S, G', P, z, evalEqZero_3, genIdentity, BlockDiagonalApplyLiftOfRightTheory.top z 0 (subalgebraInProof_72 E z 0) rfl, e0,
    fun β => ⟨(hh β).1, (hu β).1, fun i => ⟨?_, fun j => (hψ β i j).1⟩⟩, fun K _ φ w hw => ?_,
    fun β => ⟨(hh β).2.trans_ne (h0 β), fun i => (pt β i).trans (hx' _ _), ?_, ?_⟩⟩
  · refine (hGenData β i (l (c β) i)).trans (Eq.trans ?_ (polynomialMvPolynomial_6 β).symm)
    rw [x1, one_mul]
  · obtain ⟨c', hc'⟩ : ∃ c' : Fin (N' + 1), w c' ≠ 0 := Function.ne_iff.1 hw.1
    obtain ⟨χ, hAevalEqRingHom, hMetricIdentity_3⟩ := hχ c' K φ w hw hc'
    have ev : ∀ i (f : AddSubmonoidSubmoduleCarrier N E), χ (aeval (ξ c' i) f) = eval₂ φ (fun j => χ (ξ c' i j)) f := fun i f => by
      rw [aeval_def, eval₂_comp_left, show χ.comp (algebraMap E _) = φ from RingHom.ext hAevalEqRingHom]
      rfl
    have one : ∀ i, χ (ξ c' i (l c' i)) = 1 := fun i => by
      rw [show ξ c' i (l c' i) = 1 from Subtype.ext ((congrFun (hξ c' i) _).trans (x1 c' i)), map_one]
    have zero : ∀ i j, eval₂ φ (fun j => χ (ξ c' i j)) (G j) = 0 := fun i j => by
      have : aeval (x' c' i) (G j) = 0 := by
        rw [hx', aeval_def, ProjectiveVarieties.PrimesIntegralIdentityCondition.submoduleMemSubring _ _ _ (hom j), (g.on i).1.2 _ (Ideal.subset_span ⟨j, rfl⟩), mul_zero]
      rw [← ev, show aeval (ξ c' i) (G j) = 0 from Subtype.ext ((hIsHomogeneousEqEventuallyAll c' i _).trans this), map_zero]
    choose S' _ _ hS' _ using fun i => submoduleInProof_54 N n a b e d E K J φ G γ (l c' i) (fun j => χ (ξ c' i j)) hom aEqB_15 (one i) (zero i)
    have hCardEqSubmonoid : χ ⟨Γ c' S', hSubalgebraIdentity_57 c' S'⟩ ≠ 0 := by
      have : (⟨Γ c' S', hSubalgebraIdentity_57 c' S'⟩ : subalgebraInProof_72 E z c') = ∏ i, aeval (ξ c' i) (gam γ (l c' i) (S' i)) := Subtype.ext (by
        refine (hΓ c' S').trans (Eq.trans ?_ (map_prod (subalgebraInProof_72 E z c').val _ _).symm)
        exact Finset.prod_congr rfl fun i _ => (hIsHomogeneousEqEventuallyAll c' i _).symm)
      rw [this, map_prod]
      exact Finset.prod_ne_zero_iff.2 fun i _ => (ev i _).trans_ne (hS' i).ne_zero
    obtain ⟨β, rfl, rfl⟩ := all c' S' fun h => hCardEqSubmonoid (by rw [show (⟨Γ c' S', hSubalgebraIdentity_57 c' S'⟩ : subalgebraInProof_72 E z c') = 0 from Subtype.ext h, map_zero])
    exact ⟨β, ((congrArg (eval₂ φ w) (polynomialMvPolynomial_6 β)).trans (hMetricIdentity_3 ⟨_, hSubalgebraIdentity_57 _ _⟩ e' (he β).1)).trans_ne (mul_ne_zero (pow_ne_zero _ hc') hCardEqSubmonoid)⟩
  · refine Eq.trans ?_ (div_mul_cancel₀ ω (hAevalGt _ _ (ne β)))
    refine congrArg₂ (· * ·) (isHomogeneousEqEval β) (Eq.trans (congrArg Matrix.det (Matrix.ext fun u v => ?_)) (hΔ (c β) (S β)).symm)
    exact congrArg (D (.inr u)) (congrFun (pt β v.1) _)
  · refine Eq.trans ?_ (gLePow _ _ (ne β))
    refine congrArg₂ (· * ·) (congrArg (· ^ a) (isHomogeneousEqEval β)) (Eq.trans ?_ (hΓ (c β) (S β)).symm)
    exact Finset.prod_congr rfl fun i _ => congrArg (fun t => aeval t (gam γ (l (c β) i) (S β i))) (pt β i)

end ProjectiveVarieties
