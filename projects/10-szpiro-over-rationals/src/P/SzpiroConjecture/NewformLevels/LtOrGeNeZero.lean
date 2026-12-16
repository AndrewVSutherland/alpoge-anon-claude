module
public import P.SzpiroConjecture.NewformLevels.CorollariesCondition
public import P.SzpiroConjecture.NewformLevels.Isomorphic

@[expose] public section

namespace Corollaries

open UpperHalfPlane CongruenceSubgroup ModularForm Function
open scoped MatrixGroups ModularForm

open Corollaries.MdifferentiableAtConstIsBoundedAtTheory

private noncomputable def lowerTriple (G : ℍ → ℂ) (τ : ℍ) : Fin 3 → ℂ :=
  ![ModularForm.E₄ τ, ModularForm.E₆ τ, G τ]

private noncomputable def powerSeries_39 (k : ℕ) : PowerSeries ℚ :=
  PowerSeries.mk fun m =>
    if m = 0 then 1 else -(2 * k / bernoulli k) * (ArithmeticFunction.sigma (k - 1) m : ℚ)

private lemma modularFormPowerSeries {k : ℕ} (hk : 3 ≤ k) (hk2Impl : Even k) :
    HasSumCoeffCondition 1 (ModularForm.E hk)
      (PowerSeries.map (algebraMap ℚ ℂ) (powerSeries_39 k)) := by
  intro τ
  have := ModularForm.hasSum_qExpansion (ModularForm.E hk) one_pos (by simp) τ
  convert this using 2 with m
  rw [EisensteinSeries.E_qExpansion_coeff hk hk2Impl m]
  simp only [powerSeries_39, PowerSeries.coeff_map, PowerSeries.coeff_mk]
  split_ifs <;> push_cast <;> rfl

private lemma algebraMapDistinct_7 (logHeightLeNum : ModularFormMvPolynomialCondition) {M : ℕ} (hM : 5 ≤ M)
    (g : CuspForm (Gamma1 M) 2) (factorialBoundIdentity : ℕ → ℤ) (hbg : ∀ n, (qExpansion 1 g).coeff n = factorialBoundIdentity n)
    (κ : ℂ) (hκ : κ ≠ 0) (bG : ℕ → ℤ)
    (hG : ∀ τ : ℍ, HasSum (fun n : ℕ => (bG n : ℂ) * Periodic.qParam 1 τ ^ n)
      (κ * zMODEisensteinSeries M τ)) :
    ∃ (s t : Finset (Fin 3 →₀ ℕ)) (a b : (Fin 3 →₀ ℕ) → ℚ) (k : ℕ),
      (∀ α ∈ s, 4 * α 0 + 6 * α 1 + 4 * α 2 = k) ∧
      (∀ β ∈ t, 4 * β 0 + 6 * β 1 + 4 * β 2 = k + 4) ∧
      (∃ τ : ℍ, ∑ α ∈ s, (a α : ℂ) * mono α (lowerTriple (fun τ => κ * zMODEisensteinSeries M τ) τ) ≠ 0) ∧
      ∀ τ : ℍ, (∑ α ∈ s, (a α : ℂ) * mono α (lowerTriple (fun τ => κ * zMODEisensteinSeries M τ) τ)) *
        g τ ^ 2 = ∑ β ∈ t, (b β : ℂ) * mono β (lowerTriple (fun τ => κ * zMODEisensteinSeries M τ) τ) := by
  classical
  set matrixInProof_61 : ℍ → ℂ := fun τ => κ * zMODEisensteinSeries M τ with hEBound_2
  set g' : ModularForm (Gamma1 M) 2 := CuspForm.toModularFormₗ g
  have hg2 : ∀ τ, (g'.mul g') τ = g τ ^ 2 := fun τ => by
    rw [sq]
    rfl
  obtain ⟨A, B, k, hA, hB, ⟨mvPowerSeriesConstantCoeff_5, inlInProof_57⟩, hrel⟩ := logHeightLeNum M (g'.mul g') hM
  set Q : Fin 3 → PowerSeries ℚ := ![powerSeries_39 4, powerSeries_39 6,
    PowerSeries.map (Int.castRingHom ℚ) (PowerSeries.mk bG)] with hQ
  set finiteIndexInProof_54 : PowerSeries ℚ := PowerSeries.map (Int.castRingHom ℚ) (PowerSeries.mk factorialBoundIdentity) with hEuclideanDomainIdentity_2
  set ι : PowerSeries ℚ →+* PowerSeries ℂ := PowerSeries.map (algebraMap ℚ ℂ) with hι
  have hExpEqLogLeIffLeExp_2 : ∀ i, HasSumCoeffCondition 1 (fun τ => lowerTriple matrixInProof_61 τ i) (ι (Q i)) := by
    intro i
    fin_cases i
    · exact modularFormPowerSeries (k := 4) (by norm_num) (by decide)
    · exact modularFormPowerSeries (k := 6) (by norm_num) (by decide)
    · intro τ
      simpa [lowerTriple, Q, ι, PowerSeries.coeff_map, matrixInProof_61] using hG τ
  have hgexp : HasSumCoeffCondition 1 (g : ℍ → ℂ) (ι finiteIndexInProof_54) := by
    intro τ
    have : Fact (IsCusp OnePoint.infty (Gamma1 M : Subgroup (GL (Fin 2) ℝ))) :=
      ⟨Subgroup.isCusp_of_mem_strictPeriods one_pos (by simp)⟩
    have := ModularForm.hasSum_qExpansion g one_pos (by simp) τ
    simpa [finiteIndexInProof_54, ι, PowerSeries.coeff_map, hbg] using this
  have hmono : ∀ α, HasSumCoeffCondition 1 (fun τ => mono α (lowerTriple matrixInProof_61 τ)) (ι (mono α Q)) := by
    intro α
    rw [monoIdentity]
    exact HasSumCoeffCondition.mono one_pos hExpEqLogLeIffLeExp_2 α
  have hExpIdentity_60 : ∀ (u : Finset (Fin 3 →₀ ℕ)) (e : (Fin 3 →₀ ℕ) → ℂ),
      HasSumCoeffCondition 1 (fun τ => ∑ α ∈ u, e α * mono α (lowerTriple matrixInProof_61 τ))
        (∑ α ∈ u, PowerSeries.C (e α) * ι (mono α Q)) :=
    fun u e => sumGt_40 u _ _ fun α _ => (hmono α).algebraMapInProof_6 (e α)
  set c : (Fin 3 →₀ ℕ) → ℂ := fun α => A.coeff α / κ ^ α 2 with hc
  set d : (Fin 3 →₀ ℕ) → ℂ := fun β => B.coeff β / κ ^ β 2 with hd
  have heval : ∀ (P : MvPolynomial (Fin 3) ℂ) (τ : ℍ),
      MvPolynomial.eval ![ModularForm.E₄ τ, ModularForm.E₆ τ, zMODEisensteinSeries M τ] P =
        ∑ α ∈ P.support, P.coeff α / κ ^ α 2 * mono α (lowerTriple matrixInProof_61 τ) := by
    intro P τ
    rw [MvPolynomial.eval_eq']
    refine Finset.sum_congr rfl fun α _ => ?_
    simp only [mono, lowerTriple, matrixInProof_61, Fin.prod_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, mul_pow]
    field_simp
  have matInProof_7 : (∑ α ∈ A.support, PowerSeries.C (c α) * ι (mono α Q)) * (ι finiteIndexInProof_54 * ι finiteIndexInProof_54) =
      ∑ β ∈ B.support, PowerSeries.C (d β) * ι (mono β Q) := by
    refine HasSumCoeffCondition.isomorphicImpl one_pos ((hExpIdentity_60 _ c).mul one_pos (hgexp.mul one_pos hgexp)) ?_
    convert hExpIdentity_60 B.support d using 1
    funext τ
    rw [← heval B τ, ← hrel τ, heval A τ, hg2 τ, sq]
  have hcoefImpl : ∀ n, ∑ α ∈ A.support, c α * (((mono α Q * (finiteIndexInProof_54 * finiteIndexInProof_54)).coeff n : ℚ) : ℂ) =
      ∑ β ∈ B.support, d β * (((mono β Q).coeff n : ℚ) : ℂ) := by
    intro n
    have := congrArg (PowerSeries.coeff n) matInProof_7
    simpa [Finset.sum_mul, mul_assoc, ← map_mul, PowerSeries.coeff_C_mul, PowerSeries.coeff_map,
      map_sum, ι] using this
  have hA0Impl : ∑ α ∈ A.support, PowerSeries.C (c α) * ι (mono α Q) ≠ 0 := by
    intro h0
    apply inlInProof_57
    rw [heval A mvPowerSeriesConstantCoeff_5]
    have h1 := hExpIdentity_60 A.support c mvPowerSeriesConstantCoeff_5
    rw [h0] at h1
    have h2 : HasSum (fun _ : ℕ => (0 : ℂ)) (∑ α ∈ A.support, c α * mono α (lowerTriple matrixInProof_61 mvPowerSeriesConstantCoeff_5)) := by
      simpa using h1
    exact h2.unique hasSum_zero
  obtain ⟨n0, hn0Impl⟩ : ∃ n, (∑ α ∈ A.support, PowerSeries.C (c α) * ι (mono α Q)).coeff n ≠ 0 := by
    by_contra! H
    exact hA0Impl (PowerSeries.ext fun n => by simpa using H n)
  set v : ℂ := ∑ α ∈ A.support, c α * (((mono α Q).coeff n0 : ℚ) : ℂ) with hvImpl
  have hv0Impl : v ≠ 0 := by
    simpa [v, map_sum, PowerSeries.coeff_C_mul, PowerSeries.coeff_map, ι] using hn0Impl
  obtain ⟨φ, hφ⟩ : ∃ φ : Module.Dual ℚ ℂ, φ v ≠ 0 := by
    by_contra! H
    exact hv0Impl ((Module.forall_dual_apply_eq_zero_iff ℚ v).mp H)
  have hMulIdentity_349 : ∀ (z : ℂ) (r : ℚ), φ (z * (r : ℂ)) = φ z * r := by
    intro z r
    rw [mul_comm, ← Rat.smul_def, map_smul, smul_eq_mul, mul_comm]
  set a : (Fin 3 →₀ ℕ) → ℚ := fun α => φ (c α) with ha
  set b : (Fin 3 →₀ ℕ) → ℚ := fun β => φ (d β) with hb
  have hSupportIdentity_15 : ∑ α ∈ A.support, PowerSeries.C (a α) * (mono α Q * (finiteIndexInProof_54 * finiteIndexInProof_54)) =
      ∑ β ∈ B.support, PowerSeries.C (b β) * mono β Q := by
    ext n
    have := congrArg φ (hcoefImpl n)
    simp only [map_sum, hMulIdentity_349] at this
    simpa [PowerSeries.coeff_C_mul, map_sum, a, b] using this
  have hw : ∀ {P : MvPolynomial (Fin 3) ℂ} {m : ℕ}, P.IsWeightedHomogeneous ![4, 6, 4] m →
      ∀ α ∈ P.support, 4 * α 0 + 6 * α 1 + 4 * α 2 = m := by
    intro P m hP α hα
    have := hP (MvPolynomial.mem_support_iff.mp hα)
    simpa [Finsupp.weight_apply, Finsupp.sum_fintype, Fin.sum_univ_three, mul_comm] using this
  refine ⟨A.support, B.support, a, b, k, hw hA, hw hB, ?_, ?_⟩
  · by_contra! H
    have h1 : HasSumCoeffCondition 1 (fun _ => 0) (∑ α ∈ A.support, PowerSeries.C ((a α : ℚ) : ℂ) *
        ι (mono α Q)) := fun τ => by
      convert hExpIdentity_60 A.support (fun α => (a α : ℂ)) τ using 1
      exact (H τ).symm
    have h0 := congrArg (PowerSeries.coeff n0) (HasSumCoeffCondition.aEqZero one_pos h1)
    apply hφ
    have h3 : φ v = ∑ α ∈ A.support, a α * (mono α Q).coeff n0 := by
      simp only [v, map_sum, hMulIdentity_349, a]
    rw [h3]
    exact_mod_cast (by simpa [map_sum, PowerSeries.coeff_C_mul, PowerSeries.coeff_map, ι]
      using h0 : ∑ α ∈ A.support, ((a α : ℚ) : ℂ) * (((mono α Q).coeff n0 : ℚ) : ℂ) = 0)
  · intro τ
    have hL := (hExpIdentity_60 A.support (fun α => (a α : ℂ))).mul one_pos (hgexp.mul one_pos hgexp)
    have hR := hExpIdentity_60 B.support (fun β => (b β : ℂ))
    have indepInProof_39 : (∑ α ∈ A.support, PowerSeries.C ((a α : ℚ) : ℂ) * ι (mono α Q)) * (ι finiteIndexInProof_54 * ι finiteIndexInProof_54) =
        ∑ β ∈ B.support, PowerSeries.C ((b β : ℚ) : ℂ) * ι (mono β Q) := by
      have := congrArg ι hSupportIdentity_15
      simpa [map_sum, map_mul, Finset.sum_mul, mul_assoc, ι] using this
    have h1 := hL τ
    rw [indepInProof_39] at h1
    rw [sq]
    exact h1.unique (hR τ)

private lemma monoIdentity_13 (s : Finset (Fin 3 →₀ ℕ)) (a : (Fin 3 →₀ ℕ) → ℚ) (k : ℕ)
    (hs : ∀ α ∈ s, 4 * α 0 + 6 * α 1 + 4 * α 2 = k) (j : ℂ) (x : Fin 3 → ℂ) :
    ∑ α ∈ s, (a α : ℂ) * mono α ![j ^ 4 * x 0, j ^ 6 * x 1, j ^ 4 * x 2] =
      j ^ k * ∑ α ∈ s, (a α : ℂ) * mono α x := by
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun α hα => ?_
  rw [monoIdentity_8, hs α hα]
  ring

private lemma denomIdentity {k : ℤ} (f : ModularForm 𝒮ℒ k)
    (γ : SL(2, ℤ)) (τ : ℍ) : f (γ • τ) = denom γ τ ^ k * f τ :=
  SlashInvariantForm.slash_action_eqn'' f (γ := Matrix.SpecialLinearGroup.mapGL ℝ γ)
    (MonoidHom.mem_range.mpr ⟨γ, rfl⟩) τ

private lemma lowerTripleEqDenom (G : ℍ → ℂ) (γ : SL(2, ℤ)) (τ : ℍ) :
    lowerTriple G (γ • τ) = ![denom γ τ ^ 4 * lowerTriple (G ∣[(4 : ℤ)] γ) τ 0,
      denom γ τ ^ 6 * lowerTriple (G ∣[(4 : ℤ)] γ) τ 1,
      denom γ τ ^ 4 * lowerTriple (G ∣[(4 : ℤ)] γ) τ 2] := by
  have hd := denom_ne_zero γ τ
  have h4 := denomIdentity ModularForm.E₄ γ τ
  have h6Impl := denomIdentity ModularForm.E₆ γ τ
  have hG : (G ∣[(4 : ℤ)] γ) τ = G (γ • τ) * denom γ τ ^ (-4 : ℤ) := SL_slash_apply _ _ _
  generalize denom γ τ = j at hd h4 h6Impl hG
  ext m
  fin_cases m
  · simpa [lowerTriple] using h4
  · simpa [lowerTriple] using h6Impl
  · simp only [lowerTriple, Fin.reduceFinMk, Matrix.cons_val]
    rw [hG, zpow_neg]
    field_simp

private lemma monoIdentity_18 (g G : ℍ → ℂ) (γ : SL(2, ℤ)) (c : ℂ)
    (hg : g ∣[(2 : ℤ)] γ = c • g)
    (s t : Finset (Fin 3 →₀ ℕ)) (a b : (Fin 3 →₀ ℕ) → ℚ) (k : ℕ)
    (hs : ∀ α ∈ s, 4 * α 0 + 6 * α 1 + 4 * α 2 = k)
    (ht : ∀ β ∈ t, 4 * β 0 + 6 * β 1 + 4 * β 2 = k + 4)
    (hrel : ∀ τ : ℍ, (∑ α ∈ s, (a α : ℂ) * mono α (lowerTriple G τ)) * g τ ^ 2 =
      ∑ β ∈ t, (b β : ℂ) * mono β (lowerTriple G τ)) (τ : ℍ) :
    (∑ α ∈ s, (a α : ℂ) * mono α (lowerTriple (G ∣[(4 : ℤ)] γ) τ)) * c ^ 2 * g τ ^ 2 =
      ∑ β ∈ t, (b β : ℂ) * mono β (lowerTriple (G ∣[(4 : ℤ)] γ) τ) := by
  have hd := denom_ne_zero γ τ
  have h1 := hrel (γ • τ)
  have hLamBound_5 : (g ∣[(2 : ℤ)] γ) τ = g (γ • τ) * denom γ τ ^ (-2 : ℤ) := SL_slash_apply _ _ _
  rw [hg] at hLamBound_5
  rw [lowerTripleEqDenom, monoIdentity_13 s a k hs, monoIdentity_13 t b (k + 4) ht] at h1
  generalize denom γ τ = j at hd h1 hLamBound_5
  simp only [Pi.smul_apply, smul_eq_mul, zpow_neg] at hLamBound_5
  have hPowIdentity_849 : g (γ • τ) = j ^ 2 * (c * g τ) := by
    rw [hLamBound_5]
    field_simp
  rw [hPowIdentity_849] at h1
  have hj : j ^ (k + 4) ≠ 0 := pow_ne_zero _ hd
  apply mul_left_cancel₀ hj
  rw [← h1]
  ring

private lemma monoIdentity_17 {M N : ℕ} (g : CuspForm (Gamma1 M) 2) (G : ℍ → ℂ) (z : ℂ)
    (hg : (g : ℍ → ℂ) ∣[(2 : ℤ)] matrixDetFinTwo N = z • (g : ℍ → ℂ))
    (s t : Finset (Fin 3 →₀ ℕ)) (a b : (Fin 3 →₀ ℕ) → ℚ) (k : ℕ)
    (hs : ∀ α ∈ s, 4 * α 0 + 6 * α 1 + 4 * α 2 = k)
    (ht : ∀ β ∈ t, 4 * β 0 + 6 * β 1 + 4 * β 2 = k + 4)
    (hrel : ∀ τ : ℍ, (∑ α ∈ s, (a α : ℂ) * mono α (lowerTriple G τ)) * g τ ^ 2 =
      ∑ β ∈ t, (b β : ℂ) * mono β (lowerTriple G τ)) (i : ℕ) :
    (∀ τ : ℍ, (∑ α ∈ s, (a α : ℂ) * mono α (lowerTriple (G ∣[(4 : ℤ)] (matrixDetFinTwo N ^ i)) τ)) *
      (z ^ i) ^ 2 * g τ ^ 2 =
        ∑ β ∈ t, (b β : ℂ) * mono β (lowerTriple (G ∣[(4 : ℤ)] (matrixDetFinTwo N ^ i)) τ)) ∧
    ((∃ τ : ℍ, ∑ α ∈ s, (a α : ℂ) * mono α (lowerTriple G τ) ≠ 0) →
      ∃ τ : ℍ, ∑ α ∈ s, (a α : ℂ) * mono α (lowerTriple (G ∣[(4 : ℤ)] (matrixDetFinTwo N ^ i)) τ) ≠ 0) := by
  have hgi : ∀ n : ℕ, (g : ℍ → ℂ) ∣[(2 : ℤ)] (matrixDetFinTwo N ^ n) = z ^ n • (g : ℍ → ℂ) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ, SlashAction.slash_mul, ih, SL_smul_slash, hg, smul_smul, pow_succ]
  refine ⟨monoIdentity_18 g G _ _ (hgi i) s t a b k hs ht hrel, ?_⟩
  rintro ⟨τ₀, isSymmInProof_32⟩
  refine ⟨(matrixDetFinTwo N ^ i)⁻¹ • τ₀, fun h0 => isSymmInProof_32 ?_⟩
  have := lowerTripleEqDenom G (matrixDetFinTwo N ^ i) ((matrixDetFinTwo N ^ i)⁻¹ • τ₀)
  rw [smul_inv_smul] at this
  rw [this, monoIdentity_13 s a k hs, h0, mul_zero]

private lemma monoGt {h : ℝ} (hh : 0 < h) {G : ℍ → ℂ} {c : Fin 3 → PowerSeries ℂ}
    (h0 : HasSumCoeffCondition h ModularForm.E₄ (c 0)) (h1 : HasSumCoeffCondition h ModularForm.E₆ (c 1))
    (h2 : HasSumCoeffCondition h G (c 2)) (s : Finset (Fin 3 →₀ ℕ)) (a : (Fin 3 →₀ ℕ) → ℚ) :
    HasSumCoeffCondition h (fun τ => ∑ α ∈ s, (a α : ℂ) * mono α (lowerTriple G τ))
      (∑ α ∈ s, PowerSeries.C (a α : ℂ) * mono α c) := by
  refine sumGt_40 s _ _ fun α _ => ?_
  have hF : ∀ j, HasSumCoeffCondition h (![⇑ModularForm.E₄, ⇑ModularForm.E₆, G] j) (c j) := by
    intro j; fin_cases j <;> assumption
  refine ((HasSumCoeffCondition.mono hh hF α).algebraMapInProof_6 (a α : ℂ)).congr fun τ => ?_
  congr 2
  funext j; fin_cases j <;> rfl

theorem ltOrGeNeZero : CorollariesCondition_301 := by
  intro logHeightLeNum hexpImpl M h _ g b t hHDvdM hValuePos_36 hg0 hb hsizeInProof_3 u
  rcases Nat.lt_or_ge h 2 with h1 | h2
  · have : h = 1 := by have := NeZero.pos h; omega
    subst this
    exact Subsingleton.elim _ _
  obtain ⟨κ, hκ, hE⟩ := hexpImpl
  obtain ⟨bG, r, hG, hS⟩ := hE M h hHDvdM (by omega)
  have varsX_3 : 5 ≤ M := by have := Nat.div_le_self M h; omega
  obtain ⟨s, tt, a, bbImpl, k, hs, ht, hNeInProof, hrel⟩ := algebraMapDistinct_7 logHeightLeNum varsX_3 g b hb κ hκ bG hG
  set N := M / h with hN
  set SubringMvPolynomialCondition : ℍ → ℂ := fun τ => κ * zMODEisensteinSeries M τ with hGf
  have hHMemR : (0 : ℝ) < h := by exact_mod_cast NeZero.pos h
  have hpos : 0 < h := NeZero.pos h
  have hPowIdentity_609 : ∀ (i : ℕ) (τ : ℍ), (SubringMvPolynomialCondition ∣[(4 : ℤ)] (matrixDetFinTwo N ^ i)) τ =
      κ * (zMODEisensteinSeries M ∣[(4 : ℤ)] (matrixDetFinTwo N ^ i)) τ := by
    intro i τ
    have : SubringMvPolynomialCondition = κ • zMODEisensteinSeries M := rfl
    rw [this, SL_smul_slash]
    rfl
  let S : ℕ → PowerSeries ℂ := fun i => PowerSeries.mk fun n =>
    ∑ d : ZMod h, (r n (i * d) : ℂ) * ZMod.stdAddChar d
  have hPowEqBy_79 : ∀ i : ℕ, i.Coprime h → HasSumCoeffCondition h (SubringMvPolynomialCondition ∣[(4 : ℤ)] (matrixDetFinTwo N ^ i)) (S i) := by
    intro i hi τ
    simpa [S, hPowIdentity_609, PowerSeries.coeff_mk] using hS i hi τ
  let matrixCondition_7 : PowerSeries ℚ := powerSeries_16 h (powerSeries_39 4)
  let hMap_9 : PowerSeries ℚ := powerSeries_16 h (powerSeries_39 6)
  have hMap_7 : HasSumCoeffCondition h ModularForm.E₄ (PowerSeries.map (algebraMap ℚ ℂ) matrixCondition_7) := by
    simpa [matrixCondition_7, powerSeriesIdentity_30] using (modularFormPowerSeries (k := 4) (by norm_num) (by decide)).powerSeries_16 hpos
  have hModularFormEqBy : HasSumCoeffCondition h ModularForm.E₆ (PowerSeries.map (algebraMap ℚ ℂ) hMap_9) := by
    simpa [hMap_9, powerSeriesIdentity_30] using (modularFormPowerSeries (k := 6) (by norm_num) (by decide)).powerSeries_16 hpos
  have : Fact (IsCusp OnePoint.infty (Gamma1 M : Subgroup (GL (Fin 2) ℝ))) :=
    ⟨Subgroup.isCusp_of_mem_strictPeriods one_pos (by simp)⟩
  have hg1 : HasSumCoeffCondition 1 g (qExpansion 1 g) := fun τ =>
    ModularForm.hasSum_qExpansion g one_pos (by simp) τ
  let rulesImpl : PowerSeries ℚ := PowerSeries.map (Int.castRingHom ℚ) (PowerSeries.mk b)
  have hQExpansionIdentity : PowerSeries.map (algebraMap ℚ ℂ) rulesImpl = qExpansion 1 g := by
    ext n
    simp [rulesImpl, hb]
  let powerSeriesPowerSeries_2 : PowerSeries ℚ := powerSeries_16 h (rulesImpl * rulesImpl)
  let powerSeriesAlgebraMap_2 : PowerSeries ℂ := PowerSeries.map (algebraMap ℚ ℂ) powerSeriesPowerSeries_2
  have hg2 : HasSumCoeffCondition h (fun τ => g τ ^ 2) powerSeriesAlgebraMap_2 := by
    have := ((hg1.mul one_pos hg1).powerSeries_16 hpos).congr fun τ => (sq (g τ)).symm
    simpa [powerSeriesAlgebraMap_2, powerSeriesPowerSeries_2, powerSeriesIdentity_30, hQExpansionIdentity] using this
  have hG2Impl : powerSeriesAlgebraMap_2 ≠ 0 := by
    have hq : qExpansion 1 g ≠ 0 := by
      intro h0
      apply hg0
      ext τ
      simpa [h0] using (hg1 τ).tsum_eq.symm
    simp only [powerSeriesAlgebraMap_2, powerSeriesPowerSeries_2, powerSeriesIdentity_30, map_mul, hQExpansionIdentity]
    exact powerSeriesNeZero hpos (mul_ne_zero hq hq)
  let V : (ZMod h)ˣ → Fin 3 → PowerSeries ℂ := fun w =>
    ![PowerSeries.map (algebraMap ℚ ℂ) matrixCondition_7, PowerSeries.map (algebraMap ℚ ℂ) hMap_9,
      S ((w⁻¹ : (ZMod h)ˣ) : ZMod h).val]
  let X : (ZMod h)ˣ → PowerSeries ℂ := fun w =>
    ∑ α ∈ s, PowerSeries.C (a α : ℂ) * mono α (V w)
  let Y : (ZMod h)ˣ → PowerSeries ℂ := fun w =>
    ∑ β ∈ tt, PowerSeries.C (bbImpl β : ℂ) * mono β (V w)
  have hz : ∀ (x : ZMod h) (n : ℕ), ZMod.stdAddChar x ^ n = ZMod.stdAddChar ((n : ZMod h) * x) :=
    fun x n => by rw [← AddChar.map_nsmul_eq_pow, nsmul_eq_mul]
  have hB : ∀ w : (ZMod h)ˣ,
      X w * PowerSeries.C (ZMod.stdAddChar (2 * t * ((w⁻¹ : (ZMod h)ˣ) : ZMod h))) * powerSeriesAlgebraMap_2 -
        Y w = 0 := by
    intro w
    obtain ⟨i, hi⟩ : ∃ i : ℕ, i = ((w⁻¹ : (ZMod h)ˣ) : ZMod h).val := ⟨_, rfl⟩
    have hcop : i.Coprime h := hi ▸ ZMod.val_coe_unit_coprime _
    obtain ⟨hEvalIdentity_2, -⟩ := monoIdentity_17 g SubringMvPolynomialCondition (ZMod.stdAddChar t) hsizeInProof_3 s tt a bbImpl k hs ht hrel i
    have hLe_48 := hPowEqBy_79 i hcop
    subst hi
    have hX := monoGt (c := V w) hHMemR hMap_7 hModularFormEqBy hLe_48 s a
    have hY := monoGt (c := V w) hHMemR hMap_7 hModularFormEqBy hLe_48 tt bbImpl
    have hzzImpl : (ZMod.stdAddChar t ^ ((w⁻¹ : (ZMod h)ˣ) : ZMod h).val) ^ 2 =
        ZMod.stdAddChar (2 * t * ((w⁻¹ : (ZMod h)ˣ) : ZMod h)) := by
      rw [← pow_mul, hz]
      congr 1
      push_cast [ZMod.natCast_val, ZMod.cast_id]
      ring
    have hc := powerSeriesGt_5 (h : ℝ) ((ZMod.stdAddChar t ^ ((w⁻¹ : (ZMod h)ˣ) : ZMod h).val) ^ 2)
    rw [hzzImpl] at hc
    have hallImpl := ((hX.mul hHMemR hc).mul hHMemR hg2).intermediateFieldGt hY
    have h0 : HasSumCoeffCondition h (fun _ => 0)
        (X w * PowerSeries.C (ZMod.stdAddChar (2 * t * ((w⁻¹ : (ZMod h)ˣ) : ZMod h))) * powerSeriesAlgebraMap_2 -
          Y w) :=
      hallImpl.congr fun τ => by
        have := hEvalIdentity_2 τ
        rw [hzzImpl] at this
        rw [this, sub_self]
    exact HasSumCoeffCondition.aEqZero hHMemR h0
  let CP : PowerSeries ℚ →+* PowerSeries (Polynomial ℚ) := PowerSeries.map Polynomial.C
  let T : PowerSeries (Polynomial ℚ) := PowerSeries.mk fun n =>
    ∑ d : ZMod h, Polynomial.C (r n d) * Polynomial.X ^ d.val
  let mvPolynomialInProof_274 : Fin 3 → PowerSeries (Polynomial ℚ) := ![CP matrixCondition_7, CP hMap_9, T]
  let Φ : PowerSeries (Polynomial ℚ) :=
    (∑ α ∈ s, PowerSeries.C (Polynomial.C (a α)) * mono α mvPolynomialInProof_274) *
      PowerSeries.C (Polynomial.X ^ (2 * t).val) * CP powerSeriesPowerSeries_2 -
    ∑ β ∈ tt, PowerSeries.C (Polynomial.C (bbImpl β)) * mono β mvPolynomialInProof_274
  let ev : (ZMod h)ˣ → PowerSeries (Polynomial ℚ) →+* PowerSeries ℂ := fun w =>
    PowerSeries.map (Polynomial.aeval (ZMod.stdAddChar (w : ZMod h))).toRingHom
  have hPolynomialEqMvPolynomial : ∀ w (Q : PowerSeries ℚ), ev w (CP Q) = PowerSeries.map (algebraMap ℚ ℂ) Q := by
    intro w Q
    ext n
    simp [ev, CP]
  have hMvPolynomialIdentity_90 : ∀ w, (fun j => ev w (mvPolynomialInProof_274 j)) = V w := by
    intro w
    funext j
    fin_cases j
    · exact hPolynomialEqMvPolynomial w matrixCondition_7
    · exact hPolynomialEqMvPolynomial w hMap_9
    · ext n
      simp only [ev, mvPolynomialInProof_274, T, V, S, PowerSeries.coeff_map]
      simp [map_sum, zModIdentity_85]
  have logHeightLeFinrank : ∀ w, ev w Φ =
      X w * PowerSeries.C (ZMod.stdAddChar (2 * t * (w : ZMod h))) * powerSeriesAlgebraMap_2 - Y w := by
    intro w
    have hPowerSeriesIdentity_22 : ∀ q : ℚ, ev w (PowerSeries.C (Polynomial.C q)) = PowerSeries.C (q : ℂ) := by
      intro q
      simp only [ev, PowerSeries.map_C]
      congr 1
      simp
    have hPowerSeriesIdentity_6 : ev w (PowerSeries.C (Polynomial.X ^ (2 * t).val)) =
        PowerSeries.C (ZMod.stdAddChar (2 * t * (w : ZMod h))) := by
      simp only [ev, PowerSeries.map_C]
      congr 1
      simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_pow, Polynomial.aeval_X]
      rw [hz, ZMod.natCast_zmod_val, mul_comm]
    simp only [Φ, map_sub, map_mul, map_sum, monoIdentity, hMvPolynomialIdentity_90, hPolynomialEqMvPolynomial, hPowerSeriesIdentity_22, hPowerSeriesIdentity_6, X, Y, powerSeriesAlgebraMap_2]
  have hMvPolynomialIdentity_12 : ev 1 Φ = 0 := by
    rw [logHeightLeFinrank]
    simpa using hB 1
  have hMvPolynomialEqAlgebraMap_3 : ∀ w, ev w Φ = 0 := by
    intro w
    ext n
    have h1 := congrArg (PowerSeries.coeff n) hMvPolynomialIdentity_12
    simp only [ev, PowerSeries.coeff_map, map_zero, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
      Units.val_one] at h1 ⊢
    exact polynomialEqZero_14 h1 w
  have key := (logHeightLeFinrank u).symm.trans (hMvPolynomialEqAlgebraMap_3 u)
  have key2Impl := hB u
  have hXLeExp : X u ≠ 0 := by
    obtain ⟨-, hne'⟩ := monoIdentity_17 g SubringMvPolynomialCondition (ZMod.stdAddChar t) hsizeInProof_3 s tt a bbImpl k hs ht hrel
      ((u⁻¹ : (ZMod h)ˣ) : ZMod h).val
    obtain ⟨hOneBound_28, hτ1⟩ := hne' hNeInProof
    exact (monoGt (c := V u) hHMemR hMap_7 hModularFormEqBy (hPowEqBy_79 _ (ZMod.val_coe_unit_coprime _)) s a).lamNeZero
      hτ1
  have hdiff : X u * powerSeriesAlgebraMap_2 * (PowerSeries.C (ZMod.stdAddChar (2 * t * (u : ZMod h))) -
      PowerSeries.C (ZMod.stdAddChar (2 * t * ((u⁻¹ : (ZMod h)ˣ) : ZMod h)))) = 0 := by
    linear_combination key - key2Impl
  rcases mul_eq_zero.mp hdiff with h0 | h0
  · exact absurd h0 (mul_ne_zero hXLeExp hG2Impl)
  · have h1 := congrArg (PowerSeries.coeff 0) (sub_eq_zero.mp h0)
    simp only [PowerSeries.coeff_zero_C] at h1
    have h2 := ZMod.injective_stdAddChar h1
    have hu : ((u⁻¹ : (ZMod h)ˣ) : ZMod h) * u = 1 := Units.inv_mul u
    calc 2 * t * ((u : ZMod h) ^ 2 - 1)
        = (2 * t * (u : ZMod h) - 2 * t * ((u⁻¹ : (ZMod h)ˣ) : ZMod h)) * u := by
          linear_combination (2 * t) * hu
      _ = 0 := by rw [h2, sub_self, zero_mul]

end Corollaries
