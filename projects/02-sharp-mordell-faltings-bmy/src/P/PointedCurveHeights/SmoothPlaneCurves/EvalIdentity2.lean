import P.PointedCurveHeights.SmoothPlaneCurves.PointedCech
import P.PointedCurveHeights.SmoothPlaneCurves.EvalMemIdeal
import P.PointedCurveHeights.SmoothPlaneCurves.MvPowerSeries2
import P.PointedCurveHeights.SmoothPlaneCurves.Specialize
import P.PointedCurveHeights.SmoothPlaneCurves.ExistsMatrixFull

noncomputable section

open MvPolynomial

namespace Arithmetic.MilnorWood.PlaneCurves
open FiltrationWeightTheory PderivPowPderivCMulTheory SumEqAddSumComplMemSpanInsertTheory SumComplAddSumFinsuppAntidiagTheory

namespace SpaceContDiffAtFderivMemLpData

theorem sumEqAdd_17 {M : Type*} [AddCommMonoid M] (i : Fin 3) (f : Fin 3 → M) :
    ∑ j ∈ ({i}ᶜ : Finset (Fin 3)), f j = f (i + 1) + f (i + 2) := by
  have hs : ({i}ᶜ : Finset (Fin 3)) = {i + 1, i + 2} := by fin_cases i <;> decide
  rw [hs, Finset.sum_pair (by fin_cases i <;> decide)]

theorem evalIdentity_421 {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) (x : Fin 3 → R)
    (p : MvPolynomial (Fin 3) R) : φ (eval x p) = eval (φ ∘ x) (map φ p) := by
  rw [eval_map]
  show φ (eval₂ (RingHom.id R) x p) = _
  rw [eval₂_comp_left, RingHom.comp_id]

theorem cEqZero_4 {E : CardSubmoduleCondition_2} {n : ℕ}
    (h : (X none : SubringOrderExponentTestData) ^ (n + 1) ∣ X none ^ n * rename some E) : E = 0 := by
  obtain ⟨c, hc⟩ := h
  have h1 : rename some E = X none * c := by
    apply mul_left_cancel₀ (pow_ne_zero n (X_ne_zero (none : Option SumEqAddSumComplCarrier)))
    rw [hc]; ring
  have h2 := congrArg (aeval (R := ℤ) (fun o : Option SumEqAddSumComplCarrier => o.elim (0 : CardSubmoduleCondition_2) X)) h1
  rw [aeval_rename, map_mul, aeval_X] at h2
  have h3 : ((fun o : Option SumEqAddSumComplCarrier => o.elim (0 : CardSubmoduleCondition_2) X) ∘ some) = X := rfl
  rw [h3, aeval_X_left_apply] at h2
  simpa using h2

def evalIdentity_27 (i : Fin 3) (δ : ℕ) (l k : Fin 3) : CardSubmoduleCondition_2 :=
  eval (denInProof i) (pderiv l (pderiv k (finsuppAntidiagUniv_2 δ)))

theorem powDvdEval_6 {i : Fin 3} {δ : ℕ} (hδ : 1 ≤ δ) {u : Fin 3 → ℤ} (hu : u i = 0) :
    (X none : SubringOrderExponentTestData) ^ 2 ∣ existsMatrixFull i δ u (eval (denInProof i) (finsuppAntidiagUniv_2 δ)) ∧
    (X none : SubringOrderExponentTestData) ^ 3 ∣ 2 * existsMatrixFull i δ u (eval (denInProof i) (finsuppAntidiagUniv_2 δ)) -
      X none ^ 2 * rename some (∑ j, ∑ k, (u j : CardSubmoduleCondition_2) * (u k : CardSubmoduleCondition_2) * evalIdentity_27 i δ j k) ∧
    ∀ k, k ≠ i → ((X none : SubringOrderExponentTestData) ^ 2 ∣ existsMatrixFull i δ u (eval (denInProof i) (pderiv k (finsuppAntidiagUniv_2 δ))) +
      X none * rename some (∑ l, (u l : CardSubmoduleCondition_2) * evalIdentity_27 i δ l k) ∧
      (X none : SubringOrderExponentTestData) ∣ existsMatrixFull i δ u (eval (denInProof i) (pderiv k (finsuppAntidiagUniv_2 δ)))) := by
  set s : SubringOrderExponentTestData := X none with hs
  set P0 : Fin 3 → SubringOrderExponentTestData := fun j => rename some (denInProof i j) with hP0
  set V : Fin 3 → SubringOrderExponentTestData := fun j => (u j : SubringOrderExponentTestData) with hV
  set B := renameToRingHom_3 i δ with hBdefImpl
  have hP : renameDen i u = P0 + s • V := by
    funext j; simp [renameDen, P0, V, s, smul_eq_mul, mul_comm]
  have hFilterIdentity : V i = 0 := by simp [V, hu]
  have hξ : denInProof i i = 1 := by simp [denInProof]
  have hmapImpl : ∀ p : MvPolynomial (Fin 3) CardSubmoduleCondition_2,
      eval P0 (map (rename (some : SumEqAddSumComplCarrier → Option SumEqAddSumComplCarrier)).toRingHom p) =
        rename some (eval (denInProof i) p) := by
    intro p; exact (evalIdentity_421 (rename (R := ℤ) (some : SumEqAddSumComplCarrier → Option SumEqAddSumComplCarrier)).toRingHom (denInProof i) p).symm
  have hB0 : eval P0 B = 0 := by
    rw [hBdefImpl, renameToRingHom_3, hmapImpl, evalEqZero_50 δ _ hξ, map_zero]
  have hB1 : ∀ k, k ≠ i → eval P0 (pderiv k B) = 0 := by
    intro k hk
    rw [hBdefImpl, renameToRingHom_3, pderiv_map, hmapImpl, evalEqZero_45 δ _ hξ hk, map_zero]
  have hB2 : ∀ l k, l ≠ i → k ≠ i → eval P0 (pderiv l (pderiv k B)) = rename some (evalIdentity_27 i δ l k) := by
    intro l k hl hk
    rw [hBdefImpl, renameToRingHom_3, pderiv_map, pderiv_map, hmapImpl, map_sub, map_sub,
      pderivEqZero_10 δ _ _ hl hk, sub_zero]
    rfl
  have hlinImpl : ∑ k, V k * eval P0 (pderiv k B) = 0 := Finset.sum_eq_zero fun k _ => by
    by_cases hk : k = i
    · rw [hk, hFilterIdentity, zero_mul]
    · rw [hB1 k hk, mul_zero]
  have e1 : s ^ 2 ∣ eval (renameDen i u) B := by
    have h := evalMemIdeal_5 B P0 V s
    rw [Ideal.mem_span_singleton, hB0, hlinImpl, mul_zero, sub_zero, sub_zero] at h
    rwa [hP]
  have e2 : ∀ k, k ≠ i → s ∣ eval (renameDen i u) (pderiv k B) := by
    intro k hk
    have h := evalMemIdeal (pderiv k B) P0 V s
    rw [Ideal.mem_span_singleton, hB1 k hk, sub_zero] at h
    rwa [hP]
  have e3Impl : ∀ k, k ≠ i → s ^ 2 ∣ eval (renameDen i u) (pderiv k B) -
      s * rename some (∑ l, (u l : CardSubmoduleCondition_2) * evalIdentity_27 i δ l k) := by
    intro k hk
    have h := evalMemIdeal_5 (pderiv k B) P0 V s
    have hsum : ∑ l, V l * eval P0 (pderiv l (pderiv k B)) =
        rename some (∑ l, (u l : CardSubmoduleCondition_2) * evalIdentity_27 i δ l k) := by
      rw [map_sum]
      refine Finset.sum_congr rfl fun l _ => ?_
      by_cases hl : l = i
      · rw [hl, hFilterIdentity, hu]; simp
      · rw [hB2 l k hl hk, map_mul, map_intCast]
    rw [Ideal.mem_span_singleton, hB1 k hk, sub_zero, hsum] at h
    rwa [hP]
  have e4 : s ^ 3 ∣ 2 * eval (renameDen i u) B -
      s ^ 2 * rename some (∑ j, ∑ k, (u j : CardSubmoduleCondition_2) * (u k : CardSubmoduleCondition_2) * evalIdentity_27 i δ j k) := by
    have h := evalMemIdeal_6 B P0 V s
    have hsum : ∑ j, ∑ k, V j * V k * eval P0 (pderiv j (pderiv k B)) =
        rename some (∑ j, ∑ k, (u j : CardSubmoduleCondition_2) * (u k : CardSubmoduleCondition_2) * evalIdentity_27 i δ j k) := by
      rw [map_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      by_cases hj : j = i
      · rw [hj, hFilterIdentity, hu]; simp
      by_cases hk : k = i
      · rw [hk, hFilterIdentity, hu]; simp
      rw [hB2 j k hj hk, map_mul, map_mul, map_intCast, map_intCast]
    rw [Ideal.mem_span_singleton, hB0, hlinImpl, hsum] at h
    rw [hP]; simpa using h
  have hQ : ∑ j, V j * rename some (∑ l, (u l : CardSubmoduleCondition_2) * evalIdentity_27 i δ l j) =
      rename some (∑ j, ∑ k, (u j : CardSubmoduleCondition_2) * (u k : CardSubmoduleCondition_2) * evalIdentity_27 i δ j k) := by
    simp only [V, Fin.sum_univ_three, map_add, map_mul, map_intCast]; ring
  have algebraMapInProof_147 := evalIdentity_250 (i := i) hδ hu
  refine ⟨?_, ?_, fun k hk => ⟨?_, ?_⟩⟩
  · rw [algebraMapInProof_147, pow_two]
    refine dvd_add (dvd_neg.mpr (pow_two s ▸ e1)) (mul_dvd_mul_left s (Finset.dvd_sum fun j _ => ?_))
    by_cases hj : j = i
    · rw [hj, hu]; simp
    · exact dvd_mul_of_dvd_right (e2 j hj) _
  · have hsplit : 2 * existsMatrixFull i δ u (eval (denInProof i) (finsuppAntidiagUniv_2 δ)) -
        s ^ 2 * rename some (∑ j, ∑ k, (u j : CardSubmoduleCondition_2) * (u k : CardSubmoduleCondition_2) * evalIdentity_27 i δ j k) =
        -(2 * eval (renameDen i u) B - s ^ 2 * rename some (∑ j, ∑ k, (u j : CardSubmoduleCondition_2) * (u k : CardSubmoduleCondition_2) * evalIdentity_27 i δ j k)) +
        2 * s * ∑ j, V j * (eval (renameDen i u) (pderiv j B) -
          s * rename some (∑ l, (u l : CardSubmoduleCondition_2) * evalIdentity_27 i δ l j)) := by
      rw [algebraMapInProof_147, ← hQ]; simp only [Fin.sum_univ_three, V]; ring
    rw [hsplit]
    refine dvd_add (dvd_neg.mpr e4) ?_
    rw [show s ^ 3 = s * s ^ 2 by ring, mul_comm 2 s, mul_assoc]
    refine mul_dvd_mul_left s (dvd_mul_of_dvd_right (Finset.dvd_sum fun j _ => ?_) _)
    by_cases hj : j = i
    · rw [hj, hFilterIdentity]; simp
    · exact dvd_mul_of_dvd_right (e3Impl j hj) _
  · rw [evalIdentity_215 hδ u hk]
    have := e3Impl k hk
    rw [show -eval (renameDen i u) (pderiv k (renameToRingHom_3 i δ)) + s * rename some (∑ l, (u l : CardSubmoduleCondition_2) * evalIdentity_27 i δ l k) =
      -(eval (renameDen i u) (pderiv k B) - s * rename some (∑ l, (u l : CardSubmoduleCondition_2) * evalIdentity_27 i δ l k)) by ring]
    exact dvd_neg.mpr this
  · rw [evalIdentity_215 hδ u hk]
    exact dvd_neg.mpr (e2 k hk)


theorem powDvdAdd_6 {W : Type*} [CommRing W] {s z0 a z1Impl b1Impl z2Impl b2Impl H1 H2 c1 c2 : W}
    (h0 : z0 * a + (z1Impl * b1Impl + z2Impl * b2Impl) = 0) (m0 : s ^ 2 ∣ z0) (m1 : s ^ 2 ∣ z1Impl + s * H1)
    (prodEqMul : s ^ 2 ∣ z2Impl + s * H2) (r1 : s ∣ b1Impl - c1) (r2 : s ∣ b2Impl - c2) :
    s ^ 2 ∣ s * (H1 * c1 + H2 * c2) := by
  have key : s * (H1 * c1 + H2 * c2) = z0 * a + ((z1Impl + s * H1) * b1Impl - s * (H1 * (b1Impl - c1))) +
      ((z2Impl + s * H2) * b2Impl - s * (H2 * (b2Impl - c2))) := by linear_combination -h0
  have hs : s ^ 2 = s * s := pow_two s
  rw [key]
  refine dvd_add (dvd_add (dvd_mul_of_dvd_left m0 _) (dvd_sub (dvd_mul_of_dvd_left m1 _) ?_))
    (dvd_sub (dvd_mul_of_dvd_left prodEqMul _) ?_)
  · rw [hs]; exact mul_dvd_mul_left s (dvd_mul_of_dvd_right r1 _)
  · rw [hs]; exact mul_dvd_mul_left s (dvd_mul_of_dvd_right r2 _)

theorem powDivisibility_91 {W : Type*} [CommRing W]
    {s z0 a z1Impl z2Impl artinLSeriesFilter_4 valueEqZero_94 valueEqZero_108 valueEqZero_90 Q H1 H2 c dvdMulOfDvdRight_5 dvdMulOfDvdRight_3 dvdMulOfDvdRight_4 dvdMulOfDvdRight_6 : W}
    (h0 : z0 * a + (z1Impl * z1Impl * artinLSeriesFilter_4 + z1Impl * z2Impl * valueEqZero_94 + (z2Impl * z1Impl * valueEqZero_108 + z2Impl * z2Impl * valueEqZero_90)) = 0)
    (m0 : s ^ 3 ∣ 2 * z0 - s ^ 2 * Q) (m1 : s ^ 2 ∣ z1Impl + s * H1) (prodEqMul : s ^ 2 ∣ z2Impl + s * H2)
    (n1 : s ∣ z1Impl) (n2Impl : s ∣ z2Impl) (aevalMemSubmodule : s ∣ a - c) (hSDvdSub_2 : s ∣ artinLSeriesFilter_4 - dvdMulOfDvdRight_5) (genMulMembership : s ∣ valueEqZero_94 - dvdMulOfDvdRight_3)
    (hSDvdSub : s ∣ valueEqZero_108 - dvdMulOfDvdRight_4) (hSDvdSub_3 : s ∣ valueEqZero_90 - dvdMulOfDvdRight_6) :
    s ^ 3 ∣ s ^ 2 * (Q * c + 2 * (H1 * H1 * dvdMulOfDvdRight_5 + H1 * H2 * dvdMulOfDvdRight_3 + H2 * H1 * dvdMulOfDvdRight_4 + H2 * H2 * dvdMulOfDvdRight_6)) := by
  have hPowIdentity_165 : ∀ {x y : W}, s ^ 2 ∣ x → s ∣ y → s ^ 3 ∣ x * y := fun hx hy => by
    rw [pow_succ]; exact mul_dvd_mul hx hy
  have derivationMatrixGt : ∀ {x y : W}, s ∣ x → s ^ 2 ∣ y → s ^ 3 ∣ x * y := fun hx hy => by
    rw [pow_succ']; exact mul_dvd_mul hx hy
  have term : ∀ {mulMemAdjoin aevalIdentity_14 hTermAevalIdentity DenEqvCondition b β : W}, s ^ 2 ∣ mulMemAdjoin + s * hTermAevalIdentity → s ^ 2 ∣ aevalIdentity_14 + s * DenEqvCondition → s ∣ aevalIdentity_14 → s ∣ b - β →
      s ^ 3 ∣ -((mulMemAdjoin + s * hTermAevalIdentity) * (aevalIdentity_14 * b)) + s * (hTermAevalIdentity * ((aevalIdentity_14 + s * DenEqvCondition) * b)) -
        s ^ 2 * (hTermAevalIdentity * DenEqvCondition * (b - β)) := by
    intro mulMemAdjoin aevalIdentity_14 hTermAevalIdentity DenEqvCondition b β hj hk mulIdentity_16 normLeC
    refine dvd_sub (dvd_add (dvd_neg.mpr (hPowIdentity_165 hj (dvd_mul_of_dvd_left mulIdentity_16 _)))
      (derivationMatrixGt (dvd_refl s) (dvd_mul_of_dvd_right (dvd_mul_of_dvd_left hk _) _))) ?_
    exact hPowIdentity_165 (dvd_refl _) (dvd_mul_of_dvd_right normLeC _)
  have key : s ^ 2 * (Q * c + 2 * (H1 * H1 * dvdMulOfDvdRight_5 + H1 * H2 * dvdMulOfDvdRight_3 + H2 * H1 * dvdMulOfDvdRight_4 + H2 * H2 * dvdMulOfDvdRight_6)) =
      (-((2 * z0 - s ^ 2 * Q) * a) - s ^ 2 * (Q * (a - c))) +
      2 * ((-((z1Impl + s * H1) * (z1Impl * artinLSeriesFilter_4)) + s * (H1 * ((z1Impl + s * H1) * artinLSeriesFilter_4)) - s ^ 2 * (H1 * H1 * (artinLSeriesFilter_4 - dvdMulOfDvdRight_5))) +
        (-((z1Impl + s * H1) * (z2Impl * valueEqZero_94)) + s * (H1 * ((z2Impl + s * H2) * valueEqZero_94)) - s ^ 2 * (H1 * H2 * (valueEqZero_94 - dvdMulOfDvdRight_3))) +
        (-((z2Impl + s * H2) * (z1Impl * valueEqZero_108)) + s * (H2 * ((z1Impl + s * H1) * valueEqZero_108)) - s ^ 2 * (H2 * H1 * (valueEqZero_108 - dvdMulOfDvdRight_4))) +
        (-((z2Impl + s * H2) * (z2Impl * valueEqZero_90)) + s * (H2 * ((z2Impl + s * H2) * valueEqZero_90)) - s ^ 2 * (H2 * H2 * (valueEqZero_90 - dvdMulOfDvdRight_6)))) := by
    linear_combination 2 * h0
  rw [key]
  refine dvd_add (dvd_sub (dvd_neg.mpr (dvd_mul_of_dvd_left m0 _)) (hPowIdentity_165 (dvd_refl _) (dvd_mul_of_dvd_right aevalMemSubmodule _)))
    (dvd_mul_of_dvd_right (dvd_add (dvd_add (dvd_add (term m1 m1 n1 hSDvdSub_2) (term m1 prodEqMul n2Impl genMulMembership))
      (term prodEqMul m1 n1 hSDvdSub)) (term prodEqMul prodEqMul n2Impl hSDvdSub_3)) _)

theorem finsuppEqSum_18 (i : Fin 3) (x y : ℤ) (u : Fin 3 → ℤ)
    (hu : u = Pi.single (i + 1) x + Pi.single (i + 2) y) (f : Fin 3 → CardSubmoduleCondition_2) :
    ∑ l, (u l : CardSubmoduleCondition_2) * f l = x * f (i + 1) + y * f (i + 2) := by
  subst hu
  simp [Pi.single_apply, add_mul, Finset.sum_add_distrib]

theorem sumEqAdd_10 (i : Fin 3) (x y : ℤ) (u : Fin 3 → ℤ)
    (hu : u = Pi.single (i + 1) x + Pi.single (i + 2) y) (f : Fin 3 → Fin 3 → CardSubmoduleCondition_2) :
    ∑ j, ∑ k, (u j : CardSubmoduleCondition_2) * (u k : CardSubmoduleCondition_2) * f j k =
      x * (x * f (i + 1) (i + 1) + y * f (i + 1) (i + 2)) +
        y * (x * f (i + 2) (i + 1) + y * f (i + 2) (i + 2)) := by
  simp only [mul_assoc, ← Finset.mul_sum, finsuppEqSum_18 i x y u hu]

theorem valueEqEval_5 {δ : ℕ} {Δ : MvPolynomial (Fin 3 →₀ ℕ) ℤ} (hδ : 3 ≤ δ)
    (hΔ : IsHomogeneousSupportCondition δ Δ) (i : Fin 3) :
    ∃ (a : CardSubmoduleCondition_2) (b : Fin 3 → Fin 3 → CardSubmoduleCondition_2),
      valueImpl Δ (finsuppAntidiagUniv_2 δ) = eval (denInProof i) (finsuppAntidiagUniv_2 δ) * a +
        ∑ j ∈ ({i}ᶜ : Finset (Fin 3)), ∑ k ∈ ({i}ᶜ : Finset (Fin 3)),
          eval (denInProof i) (pderiv j (finsuppAntidiagUniv_2 δ)) * eval (denInProof i) (pderiv k (finsuppAntidiagUniv_2 δ)) * b j k ∧
      ∀ l ∈ ({i}ᶜ : Finset (Fin 3)), ∀ m ∈ ({i}ᶜ : Finset (Fin 3)),
        (if l = m then a else 0) + ∑ j ∈ ({i}ᶜ : Finset (Fin 3)),
          (b l j + b j l) * eval (denInProof i) (pderiv m (pderiv j (finsuppAntidiagUniv_2 δ))) ∈ idealMvPolynomial_22 i δ := by
  have hδ1 : 1 ≤ δ := by omega
  have hδ2 : 2 ≤ δ := by omega
  have hj1 : i + 1 ≠ i := by fin_cases i <;> decide
  have hj2 : i + 2 ≠ i := by fin_cases i <;> decide
  have h12 : i + 1 ≠ i + 2 := by fin_cases i <;> decide
  have hui : ∀ x y : ℤ, (Pi.single (i + 1) x + Pi.single (i + 2) y : Fin 3 → ℤ) i = 0 := by
    intro x y; simp [hj1.symm, hj2.symm]
  have hD : valueImpl Δ (finsuppAntidiagUniv_2 δ) ∈ idealMvPolynomial_22 i δ := by
    have h := matrixMembership_36 i δ (valueImpl Δ (finsuppAntidiagUniv_2 δ))
    rwa [matrixEqZero_77 hδ1 hΔ, sub_zero] at h
  obtain ⟨a, b, hab⟩ := evalIdentity_221 hD
  rw [sumEqAdd_17] at hab
  have first : ∀ x y : ℤ,
      ((x : CardSubmoduleCondition_2) * evalIdentity_27 i δ (i + 1) (i + 1) + y * evalIdentity_27 i δ (i + 2) (i + 1)) * matrixInProof_137 i δ (b (i + 1)) +
      ((x : CardSubmoduleCondition_2) * evalIdentity_27 i δ (i + 1) (i + 2) + y * evalIdentity_27 i δ (i + 2) (i + 2)) * matrixInProof_137 i δ (b (i + 2)) = 0 := by
    intro x y
    set u : Fin 3 → ℤ := Pi.single (i + 1) x + Pi.single (i + 2) y with starProjectionInProof
    have hu : u i = 0 := hui x y
    obtain ⟨m0, -, prodEqMul⟩ := powDvdEval_6 hδ1 hu
    have h0 := valueEqZero_609 hδ1 hΔ hu
    rw [hab] at h0
    simp only [map_add, map_mul] at h0
    have r1 := renameMemIdeal_2 i δ u (b (i + 1))
    have r2 := renameMemIdeal_2 i δ u (b (i + 2))
    rw [Ideal.mem_span_singleton] at r1 r2
    have hd := powDvdAdd_6 h0 m0 (prodEqMul _ hj1).1 (prodEqMul _ hj2).1 r1 r2
    have h := cEqZero_4 (n := 1) (E := (∑ l, (u l : CardSubmoduleCondition_2) * evalIdentity_27 i δ l (i + 1)) * matrixInProof_137 i δ (b (i + 1)) +
      (∑ l, (u l : CardSubmoduleCondition_2) * evalIdentity_27 i δ l (i + 2)) * matrixInProof_137 i δ (b (i + 2))) (by
        rw [pow_one, map_add, map_mul, map_mul]; exact hd)
    rwa [finsuppEqSum_18 i x y u starProjectionInProof, finsuppEqSum_18 i x y u starProjectionInProof] at h
  have hsym : evalIdentity_27 i δ (i + 2) (i + 1) = evalIdentity_27 i δ (i + 1) (i + 2) := by
    simp only [evalIdentity_27]; rw [pderivIdentity_7]
  have hdetImpl := evalNeZero_32 i hδ2
  change evalIdentity_27 i δ (i + 1) (i + 1) * evalIdentity_27 i δ (i + 2) (i + 2) -
    evalIdentity_27 i δ (i + 1) (i + 2) * evalIdentity_27 i δ (i + 2) (i + 1) ≠ 0 at hdetImpl
  have subNeZero := first 1 0
  have hPermIdentity := first 0 1
  push_cast at subNeZero hPermIdentity
  have hb1 : matrixInProof_137 i δ (b (i + 1)) = 0 := by
    refine (mul_eq_zero.mp ?_).resolve_left hdetImpl
    linear_combination evalIdentity_27 i δ (i + 2) (i + 2) * subNeZero - evalIdentity_27 i δ (i + 1) (i + 2) * hPermIdentity
  have hb2 : matrixInProof_137 i δ (b (i + 2)) = 0 := by
    refine (mul_eq_zero.mp ?_).resolve_left hdetImpl
    linear_combination evalIdentity_27 i δ (i + 1) (i + 1) * hPermIdentity - evalIdentity_27 i δ (i + 2) (i + 1) * subNeZero
  have hm1 : b (i + 1) ∈ idealMvPolynomial_22 i δ := by
    have h := matrixMembership_36 i δ (b (i + 1)); rwa [hb1, sub_zero] at h
  have hm2Impl : b (i + 2) ∈ idealMvPolynomial_22 i δ := by
    have h := matrixMembership_36 i δ (b (i + 2)); rwa [hb2, sub_zero] at h
  obtain ⟨hOneBound_38, hAevalEqDFunLike, hAddBound_15⟩ := evalIdentity_221 hm1
  obtain ⟨hOutIdentity_2, hCardEqPolynomialIdentity, hBBound_7⟩ := evalIdentity_221 hm2Impl
  rw [sumEqAdd_17] at hAddBound_15 hBBound_7
  obtain ⟨a', b', hdec⟩ : ∃ (a' : CardSubmoduleCondition_2) (b' : Fin 3 → Fin 3 → CardSubmoduleCondition_2),
      valueImpl Δ (finsuppAntidiagUniv_2 δ) = eval (denInProof i) (finsuppAntidiagUniv_2 δ) * a' +
        ∑ j ∈ ({i}ᶜ : Finset (Fin 3)), ∑ k ∈ ({i}ᶜ : Finset (Fin 3)),
          eval (denInProof i) (pderiv j (finsuppAntidiagUniv_2 δ)) * eval (denInProof i) (pderiv k (finsuppAntidiagUniv_2 δ)) * b' j k := by
    refine ⟨a + eval (denInProof i) (pderiv (i + 1) (finsuppAntidiagUniv_2 δ)) * hOneBound_38 +
      eval (denInProof i) (pderiv (i + 2) (finsuppAntidiagUniv_2 δ)) * hOutIdentity_2,
      fun j k => if j = i + 1 then hAevalEqDFunLike k else hCardEqPolynomialIdentity k, ?_⟩
    simp only [sumEqAdd_17, h12.symm, ↓reduceIte]
    rw [hab, hAddBound_15, hBBound_7]; ring
  refine ⟨a', b', hdec, ?_⟩
  have second : ∀ x y : ℤ,
      ((x : CardSubmoduleCondition_2) * (x * evalIdentity_27 i δ (i + 1) (i + 1) + y * evalIdentity_27 i δ (i + 1) (i + 2)) +
        y * (x * evalIdentity_27 i δ (i + 2) (i + 1) + y * evalIdentity_27 i δ (i + 2) (i + 2))) * matrixInProof_137 i δ a' +
      2 * (((x : CardSubmoduleCondition_2) * evalIdentity_27 i δ (i + 1) (i + 1) + y * evalIdentity_27 i δ (i + 2) (i + 1)) *
          ((x : CardSubmoduleCondition_2) * evalIdentity_27 i δ (i + 1) (i + 1) + y * evalIdentity_27 i δ (i + 2) (i + 1)) * matrixInProof_137 i δ (b' (i + 1) (i + 1)) +
        ((x : CardSubmoduleCondition_2) * evalIdentity_27 i δ (i + 1) (i + 1) + y * evalIdentity_27 i δ (i + 2) (i + 1)) *
          ((x : CardSubmoduleCondition_2) * evalIdentity_27 i δ (i + 1) (i + 2) + y * evalIdentity_27 i δ (i + 2) (i + 2)) * matrixInProof_137 i δ (b' (i + 1) (i + 2)) +
        ((x : CardSubmoduleCondition_2) * evalIdentity_27 i δ (i + 1) (i + 2) + y * evalIdentity_27 i δ (i + 2) (i + 2)) *
          ((x : CardSubmoduleCondition_2) * evalIdentity_27 i δ (i + 1) (i + 1) + y * evalIdentity_27 i δ (i + 2) (i + 1)) * matrixInProof_137 i δ (b' (i + 2) (i + 1)) +
        ((x : CardSubmoduleCondition_2) * evalIdentity_27 i δ (i + 1) (i + 2) + y * evalIdentity_27 i δ (i + 2) (i + 2)) *
          ((x : CardSubmoduleCondition_2) * evalIdentity_27 i δ (i + 1) (i + 2) + y * evalIdentity_27 i δ (i + 2) (i + 2)) * matrixInProof_137 i δ (b' (i + 2) (i + 2))) = 0 := by
    intro x y
    set u : Fin 3 → ℤ := Pi.single (i + 1) x + Pi.single (i + 2) y with starProjectionInProof
    have hu : u i = 0 := hui x y
    obtain ⟨-, m1, prodEqMul⟩ := powDvdEval_6 hδ1 hu
    have h0 := valueEqZero_609 hδ1 hΔ hu
    rw [hdec] at h0
    simp only [sumEqAdd_17, map_add, map_mul] at h0
    have aevalMemSubmodule := renameMemIdeal_2 i δ u a'
    have hSDvdSub_2 := renameMemIdeal_2 i δ u (b' (i + 1) (i + 1))
    have genMulMembership := renameMemIdeal_2 i δ u (b' (i + 1) (i + 2))
    have hSDvdSub := renameMemIdeal_2 i δ u (b' (i + 2) (i + 1))
    have hSDvdSub_3 := renameMemIdeal_2 i δ u (b' (i + 2) (i + 2))
    rw [Ideal.mem_span_singleton] at aevalMemSubmodule hSDvdSub_2 genMulMembership hSDvdSub hSDvdSub_3
    have hd := powDivisibility_91 h0 m1 (prodEqMul _ hj1).1 (prodEqMul _ hj2).1 (prodEqMul _ hj1).2 (prodEqMul _ hj2).2 aevalMemSubmodule hSDvdSub_2 genMulMembership hSDvdSub hSDvdSub_3
    have h := cEqZero_4 (n := 2)
      (E := (∑ j, ∑ k, (u j : CardSubmoduleCondition_2) * (u k : CardSubmoduleCondition_2) * evalIdentity_27 i δ j k) * matrixInProof_137 i δ a' +
        2 * ((∑ l, (u l : CardSubmoduleCondition_2) * evalIdentity_27 i δ l (i + 1)) * (∑ l, (u l : CardSubmoduleCondition_2) * evalIdentity_27 i δ l (i + 1)) *
              matrixInProof_137 i δ (b' (i + 1) (i + 1)) +
            (∑ l, (u l : CardSubmoduleCondition_2) * evalIdentity_27 i δ l (i + 1)) * (∑ l, (u l : CardSubmoduleCondition_2) * evalIdentity_27 i δ l (i + 2)) *
              matrixInProof_137 i δ (b' (i + 1) (i + 2)) +
            (∑ l, (u l : CardSubmoduleCondition_2) * evalIdentity_27 i δ l (i + 2)) * (∑ l, (u l : CardSubmoduleCondition_2) * evalIdentity_27 i δ l (i + 1)) *
              matrixInProof_137 i δ (b' (i + 2) (i + 1)) +
            (∑ l, (u l : CardSubmoduleCondition_2) * evalIdentity_27 i δ l (i + 2)) * (∑ l, (u l : CardSubmoduleCondition_2) * evalIdentity_27 i δ l (i + 2)) *
              matrixInProof_137 i δ (b' (i + 2) (i + 2)))) (by
        simp only [map_add, map_mul, map_ofNat]; exact hd)
    rwa [sumEqAdd_10 i x y u starProjectionInProof, finsuppEqSum_18 i x y u starProjectionInProof,
      finsuppEqSum_18 i x y u starProjectionInProof] at h
  have hSecondIdentity_3 := second 1 0
  have hSecondIdentity_5 := second 0 1
  have hSecondIdentity_4 := second 1 1
  push_cast at hSecondIdentity_3 hSecondIdentity_5 hSecondIdentity_4
  rw [hsym] at hSecondIdentity_3 hSecondIdentity_5 hSecondIdentity_4 hdetImpl
  have hM : evalIdentity_27 i δ (i + 1) (i + 1) * ((matrixInProof_137 i δ (b' (i + 1) (i + 1)) + matrixInProof_137 i δ (b' (i + 1) (i + 1))) *
        evalIdentity_27 i δ (i + 1) (i + 2) + (matrixInProof_137 i δ (b' (i + 1) (i + 2)) + matrixInProof_137 i δ (b' (i + 2) (i + 1))) *
        evalIdentity_27 i δ (i + 2) (i + 2)) +
      evalIdentity_27 i δ (i + 1) (i + 2) * (matrixInProof_137 i δ a' + (matrixInProof_137 i δ (b' (i + 2) (i + 1)) + matrixInProof_137 i δ (b' (i + 1) (i + 2))) *
        evalIdentity_27 i δ (i + 1) (i + 2) + (matrixInProof_137 i δ (b' (i + 2) (i + 2)) + matrixInProof_137 i δ (b' (i + 2) (i + 2))) *
        evalIdentity_27 i δ (i + 2) (i + 2)) = 0 := by
    have h2 : (2 : CardSubmoduleCondition_2) * (evalIdentity_27 i δ (i + 1) (i + 1) * ((matrixInProof_137 i δ (b' (i + 1) (i + 1)) + matrixInProof_137 i δ (b' (i + 1) (i + 1))) *
        evalIdentity_27 i δ (i + 1) (i + 2) + (matrixInProof_137 i δ (b' (i + 1) (i + 2)) + matrixInProof_137 i δ (b' (i + 2) (i + 1))) *
        evalIdentity_27 i δ (i + 2) (i + 2)) +
      evalIdentity_27 i δ (i + 1) (i + 2) * (matrixInProof_137 i δ a' + (matrixInProof_137 i δ (b' (i + 2) (i + 1)) + matrixInProof_137 i δ (b' (i + 1) (i + 2))) *
        evalIdentity_27 i δ (i + 1) (i + 2) + (matrixInProof_137 i δ (b' (i + 2) (i + 2)) + matrixInProof_137 i δ (b' (i + 2) (i + 2))) *
        evalIdentity_27 i δ (i + 2) (i + 2))) = 0 := by
      linear_combination hSecondIdentity_4 - hSecondIdentity_3 - hSecondIdentity_5
    exact (mul_eq_zero.mp h2).resolve_left two_ne_zero
  have hcompl : ∀ l : Fin 3, l ≠ i → l = i + 1 ∨ l = i + 2 := by fin_cases i <;> decide
  have hh : ∀ m j, eval (denInProof i) (pderiv m (pderiv j (finsuppAntidiagUniv_2 δ))) = evalIdentity_27 i δ m j := fun _ _ => rfl
  intro l hl m hm
  rw [Finset.mem_compl, Finset.mem_singleton] at hl hm
  have hX := matrixMembership_36 i δ ((if l = m then a' else 0) + ∑ j ∈ ({i}ᶜ : Finset (Fin 3)),
    (b' l j + b' j l) * eval (denInProof i) (pderiv m (pderiv j (finsuppAntidiagUniv_2 δ))))
  suffices hz : matrixInProof_137 i δ ((if l = m then a' else 0) + ∑ j ∈ ({i}ᶜ : Finset (Fin 3)),
      (b' l j + b' j l) * eval (denInProof i) (pderiv m (pderiv j (finsuppAntidiagUniv_2 δ)))) = 0 by
    rwa [hz, sub_zero] at hX
  rw [map_add, map_sum, apply_ite (matrixInProof_137 i δ), map_zero, sumEqAdd_17]
  simp only [map_mul, map_add]
  rw [matrixEqEval_5 hδ1 hm hj1, matrixEqEval_5 hδ1 hm hj2, hh, hh]
  rcases hcompl l hl with rfl | rfl <;> rcases hcompl m hm with rfl | rfl
  · rw [ite_eq_left rfl]
    refine (mul_eq_zero.mp ?_).resolve_left hdetImpl
    linear_combination evalIdentity_27 i δ (i + 2) (i + 2) * hSecondIdentity_3 - evalIdentity_27 i δ (i + 1) (i + 2) * hM
  · rw [ite_eq_right h12, hsym]
    refine (mul_eq_zero.mp ?_).resolve_left hdetImpl
    linear_combination evalIdentity_27 i δ (i + 2) (i + 2) * hM - evalIdentity_27 i δ (i + 1) (i + 2) * hSecondIdentity_5
  · rw [ite_eq_right h12.symm]
    refine (mul_eq_zero.mp ?_).resolve_left hdetImpl
    linear_combination evalIdentity_27 i δ (i + 1) (i + 1) * hM - evalIdentity_27 i δ (i + 1) (i + 2) * hSecondIdentity_3
  · rw [ite_eq_left rfl, hsym]
    refine (mul_eq_zero.mp ?_).resolve_left hdetImpl
    linear_combination evalIdentity_27 i δ (i + 1) (i + 1) * hSecondIdentity_5 - evalIdentity_27 i δ (i + 1) (i + 2) * hM

end SpaceContDiffAtFderivMemLpData

end Arithmetic.MilnorWood.PlaneCurves
