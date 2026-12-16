import P.ArithmeticHyperbolicity.StalksLocalRings.Local
import P.ArithmeticHyperbolicity.StalksLocalRings.HsmoothCharZero

noncomputable section

open MvPolynomial TensorProduct Arithmetic.V.SchemeSetting Arithmetic.Hyperbolic.TensorProductMemKerTheory

namespace Arithmetic.Hyperbolic.Log.XNePrimeSpectrumTheory

variable {k K : Type} [Field k] [Algebra k ℂ] [Field K] [Algebra k K]

theorem mvPolynomialEqAlgebraMap_15 {n : ℕ} (Y : Model k K) (hK : HasTrdeg k K n)
    (hsmooth : ∀ b, Algebra.Smooth k (Y.chartImpl b)) :
    ∃ (C : Cone (Y.M + 1) n) (G : Fin C.count → MvPolynomial (Fin (Y.M + 1)) k),
      (∀ j, C.eqn j = map (algebraMap k ℂ) (G j)) ∧
      (∀ j, ∃ e, (G j).IsHomogeneous e ∧ aeval Y.x (G j) = 0) ∧ MvPolynomialIsHomogeneousCondition_18 (k := k) Y.x C.pts := by
  have : CharZero k := (algebraMap k ℂ).charZero
  obtain ⟨r, G, hMvPolynomialIdentity_27, hQuotientKerAlgEquivOfSurjective_2⟩ := mvPolynomialEqIdeal_2 (k := k) Y.x
  choose e he using fun j => (hMvPolynomialIdentity_27 j).1
  let π : ∀ b, MvPolynomial (Fin (Y.M + 1)) k →ₐ[k] Y.chartImpl b := fun b =>
    aeval fun i => ⟨Y.x i / Y.x b, Algebra.subset_adjoin ⟨i, rfl⟩⟩
  have hAevalIdentity_59 : ∀ b p, ((π b p : Y.chartImpl b) : K) = aeval (fun i => Y.x i / Y.x b) p := by
    intro b p
    change (Y.chartImpl b).val (π b p) = _
    rw [← AlgHom.comp_apply, MvPolynomial.comp_aeval]
    rfl
  have hπ : ∀ b, Function.Surjective (π b) := by
    rintro b ⟨a, ha⟩
    have ha' : a ∈ (aeval (R := k) fun i => Y.x i / Y.x b).range := by
      rw [← Algebra.adjoin_range_eq_range_aeval]
      exact ha
    obtain ⟨p, hp⟩ := ha'
    exact ⟨p, Subtype.ext ((hAevalIdentity_59 b p).trans hp)⟩
  let g : ∀ b, Option (Fin r) → MvPolynomial (Fin (Y.M + 1)) k := fun b o => o.elim (X b - 1) G
  have hkerImpl : ∀ b, Ideal.span (Set.range (g b)) = RingHom.ker (π b) := by
    intro b
    have h1 : RingHom.ker (π b) = RingHom.ker (aeval (R := k) fun i => Y.x i / Y.x b) := by
      ext p
      simp only [RingHom.mem_ker, ← hAevalIdentity_59]
      exact ⟨fun h => by rw [h]; rfl, fun h => Subtype.ext h⟩
    rw [h1, ringHomKer_5 _ _ (Y.x_ne b), Option.range_eq, Ideal.span_insert, Ideal.span_insert,
      ← hQuotientKerAlgEquivOfSurjective_2]
    rfl
  have hN : n + 1 ≤ Y.M + 1 := by
    have hspanImpl := finrankEqN_2 (F := K) (π 0) (hπ 0) (g 0) (hkerImpl 0)
    rw [finrankEqN Y hK 0] at hspanImpl
    have hNeInProof : Submodule.span K (Set.range fun j =>
        pderivInProof_2 ((IsScalarTower.toAlgHom k (Y.chartImpl 0) K).comp (π 0)) (g 0 j)) ≠ ⊥ := by
      intro h0
      have := (Submodule.span_eq_bot.mp h0) _ ⟨none, rfl⟩
      simp [g, pderivEqSingle] at this
    have hpos := Nat.pos_of_ne_zero fun h0 => hNeInProof (Submodule.finrank_eq_zero.mp h0)
    omega
  refine ⟨{ count := r
            naturalInProof_8 := Y.M + 1 - (n + 1)
            eqn := fun j => map (algebraMap k ℂ) (G j)
            dim := by omega
            homogeneous := fun j => ⟨e j, (he j).map _⟩
            smooth := ?_ }, G, fun _ => rfl, fun j => ⟨e j, he j, (hMvPolynomialIdentity_27 j).2⟩, ?_⟩
  · intro y hy0 hy
    have hPowEqAeval : ∀ j, aeval y (G j) = 0 := fun j => by
      simpa [MvPolynomial.eval_map, aeval_def] using hy j
    obtain ⟨b, hb⟩ : ∃ b, y b ≠ 0 := Function.ne_iff.mp hy0
    set z : Fin (Y.M + 1) → ℂ := (y b)⁻¹ • y with hz
    have hzb : z b = 1 := by simp [z, hb]
    have hzG : ∀ j, aeval z (G j) = 0 := fun j => by
      rw [hz, aevalEqAlgebraMap_2 (he j), hPowEqAeval j, mul_zero]
    have hle : RingHom.ker (π b) ≤ RingHom.ker (aeval (R := k) z) := by
      rw [← hkerImpl b, Ideal.span_le]
      rintro _ ⟨o, rfl⟩
      cases o with
      | none => simp [g, hzb]
      | some j => exact hzG j
    let χ : Y.chartImpl b →ₐ[k] ℂ := (Ideal.Quotient.liftₐ _ (aeval z) hle).comp
      (Ideal.quotientKerAlgEquivOfSurjective (hπ b)).symm.toAlgHom
    have hχ : ∀ p, χ (π b p) = aeval z p := by
      intro p
      have : (Ideal.quotientKerAlgEquivOfSurjective (hπ b)).symm (π b p) =
          Ideal.Quotient.mk _ p := by
        rw [AlgEquiv.symm_apply_eq]
        rfl
      change Ideal.Quotient.liftₐ _ (aeval z) hle
        ((Ideal.quotientKerAlgEquivOfSurjective (hπ b)).symm (π b p)) = _
      rw [this]
      rfl
    let : Algebra (Y.chartImpl b) ℂ := χ.toRingHom.toAlgebra
    have : IsScalarTower k (Y.chartImpl b) ℂ :=
      IsScalarTower.of_algebraMap_eq fun a => (χ.commutes a).symm
    have hφ : (IsScalarTower.toAlgHom k (Y.chartImpl b) ℂ).comp (π b) = aeval z := by
      ext i
      exact hχ (X i)
    have hspanImpl := finrankEqN_2 (F := ℂ) (π b) (hπ b) (g b) (hkerImpl b)
    rw [finrankEqD (L := K) (finrankEqN Y hK b), hφ] at hspanImpl
    set w : Fin r → Fin (Y.M + 1) → ℂ := fun j => pderivInProof_2 (aeval z) (G j) with hw
    have hrgImpl : (Set.range fun o => pderivInProof_2 (aeval z) (g b o)) =
        insert (Pi.single b 1) (Set.range w) := by
      rw [Option.range_eq]
      simp only [g, Option.elim, pderivEqSingle]
      rfl
    have hW : Module.finrank ℂ (Submodule.span ℂ (Set.range w)) = Y.M + 1 - (n + 1) := by
      have := finrankIdentity_46 z (Pi.single b 1) w
        (by simp [Pi.single_apply, hzb])
        (fun j => pderivEqZero_16 (he j) (hzG j))
      rw [← hrgImpl] at this
      omega
    obtain ⟨μ, hQuotientKerAlgEquivOfSurjective, hQuotientKerAlgEquivOfSurjective_3⟩ := linearIndependentEqSubmodule_4 w hW
    obtain ⟨h, listHeightLog, hh⟩ := toAlgHomNeIdeal (F := ℂ) (π b) (hπ b) (g b) (hkerImpl b)
      (Option.map μ) (by
        rw [hφ]
        intro o
        cases o with
        | none => exact Submodule.subset_span ⟨none, rfl⟩
        | some j =>
          have hj : w j ∈ Submodule.span ℂ (Set.range (w ∘ μ)) :=
            hQuotientKerAlgEquivOfSurjective_3 ▸ Submodule.subset_span ⟨j, rfl⟩
          refine Submodule.span_mono ?_ hj
          rintro _ ⟨a, rfl⟩
          exact ⟨some a, rfl⟩)
    have hAlgebraMapDistinct_2 : aeval z h ≠ 0 := by
      rw [← hφ, AlgHom.comp_apply]
      exact listHeightLog
    have hmem : ∀ j, h * G j ∈ Ideal.span (insert (X b - 1) (Set.range (G ∘ μ))) := by
      intro j
      have hj := hh (some j)
      rw [Option.range_eq] at hj
      exact hj
    have hH : ∀ j, ∃ H, aeval y H ≠ 0 ∧ H * G j ∈ Ideal.span (Set.range (G ∘ μ)) := fun j =>
      aevalNeIdeal_2 (f := G ∘ μ) (fun a => ⟨e (μ a), he (μ a)⟩) ⟨e j, he j⟩ hb hAlgebraMapDistinct_2
        (hmem j)
    choose H polynomialEval_20 hIdealIdentity_18 using hH
    refine ⟨μ, ?_, map (algebraMap k ℂ) (∏ j, H j), ?_, ?_⟩
    · have hgr : ∀ j, evalLeUniv (map (algebraMap k ℂ) (G j)) y = (y b) ^ (e j - 1) • w j := by
        intro j
        rw [hw, ← aevalEqPderiv_2 (he j) hb]
        funext i
        simp [evalLeUniv, pderiv_map, MvPolynomial.eval_map, aeval_def]
      convert hQuotientKerAlgEquivOfSurjective.units_smul fun a => Units.mk0 ((y b) ^ (e (μ a) - 1)) (pow_ne_zero _ hb) using 1
      funext a
      simp [hgr, Units.smul_def]
    · rw [MvPolynomial.eval_map, ← aeval_def, map_prod]
      exact Finset.prod_ne_zero_iff.mpr fun j _ => polynomialEval_20 j
    · intro j
      have h1 : (∏ i, H i) * G j ∈ Ideal.span (Set.range (G ∘ μ)) := by
        obtain ⟨c, hc⟩ := Finset.dvd_prod_of_mem H (Finset.mem_univ j)
        rw [hc, mul_comm (H j) c, mul_assoc]
        exact Ideal.mul_mem_left _ _ (hIdealIdentity_18 j)
      have h2 := Ideal.mem_map_of_mem (MvPolynomial.map (algebraMap k ℂ)) h1
      rw [Ideal.map_span, ← Set.range_comp, map_mul] at h2
      exact h2
  · intro y
    constructor
    · rintro ⟨hy0, hy⟩
      refine ⟨hy0, fun G' d hG' hx => ?_⟩
      have hPowEqAeval : ∀ j, aeval y (G j) = 0 := fun j => by
        simpa [MvPolynomial.eval_map, aeval_def] using hy j
      have hmem : G' ∈ Ideal.span (Set.range G) := hQuotientKerAlgEquivOfSurjective_2 ▸ Ideal.subset_span ⟨⟨d, hG'⟩, hx⟩
      have hle : Ideal.span (Set.range G) ≤ RingHom.ker (aeval (R := k) y) := by
        rw [Ideal.span_le]
        rintro _ ⟨j, rfl⟩
        exact hPowEqAeval j
      exact hle hmem
    · rintro ⟨hy0, hy⟩
      refine ⟨hy0, fun j => ?_⟩
      have := hy (G j) (e j) (he j) (hMvPolynomialIdentity_27 j).2
      simpa [MvPolynomial.eval_map, aeval_def] using this

end Arithmetic.Hyperbolic.Log.XNePrimeSpectrumTheory
