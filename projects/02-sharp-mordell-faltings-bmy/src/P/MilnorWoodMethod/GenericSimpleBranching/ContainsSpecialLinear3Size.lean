import P.MilnorWoodMethod.GenericSimpleBranching.ContainsSpecialLinear

noncomputable section

namespace Arithmetic.MilnorWood.MarkedCurves.CardNatAbsCondition

open Set Filter Topology Metric
open GenusImpl (small IsAdmissibleNotInPrimeCondition)
open FormsL2Norm (adjugateEqPerm aIdentity PosDefOrderCondition)
open GenusImpl (small IsAdmissibleNotInPrimeCondition)
open FormsL2Norm (adjugateEqPerm aIdentity PosDefOrderCondition)

namespace containsSpecialLinear_3

open Hyperbolic (detIdentity)

variable {X ι : Type}

theorem arithmeticIdentity_8 (c : ι → X → ℂ) (wt : ι → ℕ) (W : ℕ) (P : Finset ι) (x : X) :
    ∑ p ∈ P, ‖c p x‖ ^ (2 * (W / wt p)) =
      Arithmetic.MilnorWood.sNeMass (fun (i : Fin P.card) x =>
        c (P.equivFin.symm i).1 x ^ (W / wt (P.equivFin.symm i).1)) x := by
  simp only [Arithmetic.MilnorWood.sNeMass, detIdentity]
  rw [← Finset.sum_coe_sort P]
  rw [Equiv.sum_comp P.equivFin.symm (fun p : P => ‖c p.1 x ^ (W / wt p.1)‖ ^ 2)]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [norm_pow, ← pow_mul, mul_comm]

theorem powGt_4 [TopologicalSpace X] {m : ℕ} (R : SpaceMvPolynomialIsCoveringMapOnData X m) (hm : TopologicalSpaceMvPolynomial)
    (hR : R.MvPolynomialEvalCondition) (f : X → ℂ) (hf : R.MvPolynomialEvalCondition_3 f) (k : ℕ) : R.MvPolynomialEvalCondition_3 fun x => f x ^ k := by
  obtain ⟨h1, h2, h3, -⟩ := hm m X R hR
  induction k with
  | zero => exact h3 _ _ (h1 1) (fun x _ => by simp)
  | succ k ih => exact h3 _ _ (h2 _ _ ih hf).2 (fun x _ => by simp [pow_succ])

theorem logGt [TopologicalSpace X] {m : ℕ} (R : SpaceMvPolynomialIsCoveringMapOnData X m) (hm : TopologicalSpaceMvPolynomial)
    (hR : R.MvPolynomialEvalCondition) (c : ι → X → ℂ) (wt : ι → ℕ) (W : ℕ) (P : Finset ι)
    (hc : ∀ p, R.MvPolynomialEvalCondition_3 (c p)) (hz : ∀ x ∈ R.Ω, ∃ p ∈ P, c p x ≠ 0) :
    R.LinearIndependentCondition fun x => Real.log (∑ p ∈ P, ‖c p x‖ ^ (2 * (W / wt p))) := by
  refine ⟨P.card, fun i x => c (P.equivFin.symm i).1 x ^ (W / wt (P.equivFin.symm i).1),
    fun i => powGt_4 R hm hR _ (hc _) _, fun x hx => ?_⟩
  rw [← arithmeticIdentity_8]
  refine ⟨?_, rfl⟩
  obtain ⟨p, hp, hNeInProof⟩ := hz x hx
  exact Finset.sum_pos' (fun i _ => by positivity)
    ⟨p, hp, pow_pos (norm_pos_iff.mpr hNeInProof) _⟩

theorem andMono_2 {σ : ℂ → X} {φ χ : X → ℝ} {a b : ℝ} (t : ℝ) (hφ : LogCondition_2 σ φ a)
    (hχ : LogCondition_2 σ χ b) : LogCondition_2 σ (t • φ - χ) (t * a - b) := by
  obtain ⟨c1, h1⟩ := hφ
  obtain ⟨c2, h2⟩ := hχ
  refine ⟨|t| * c1 + c2, (h1.and h2).mono fun s hs => ?_⟩
  obtain ⟨hs1, hs2Impl⟩ := hs
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  have e : t * φ (σ s) - χ (σ s) - (t * a - b) * Real.log (‖s‖ ^ 2) =
      t * (φ (σ s) - a * Real.log (‖s‖ ^ 2)) - (χ (σ s) - b * Real.log (‖s‖ ^ 2)) := by ring
  rw [e]
  have k1Impl : |t * (φ (σ s) - a * Real.log (‖s‖ ^ 2))| ≤ |t| * c1 := by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left hs1 (abs_nonneg t)
  obtain ⟨k2Impl, k3⟩ := abs_le.mp k1Impl
  obtain ⟨k4, k5⟩ := abs_le.mp hs2Impl
  exact abs_le.mpr ⟨by linarith, by linarith⟩

theorem idealEqCard (c s : ℂ) (hs : 0 < ‖s‖) (w W : ℕ) (hdvd : w ∣ W) (bbImpl M : ℝ)
    (h : ‖c‖ * ‖s‖ ^ ((w : ℝ) * bbImpl) ≤ M) :
    ‖c‖ ^ (2 * (W / w)) ≤ (max M 0) ^ (2 * (W / w)) * ‖s‖ ^ (-(2 * (W : ℝ) * bbImpl)) := by
  have hwmImpl : (w : ℝ) * ((W / w : ℕ) : ℝ) = W := by exact_mod_cast Nat.mul_div_cancel' hdvd
  have ht : 0 < ‖s‖ ^ ((w : ℝ) * bbImpl) := Real.rpow_pos_of_pos hs _
  have h1 : ‖c‖ ≤ max M 0 * ‖s‖ ^ (-((w : ℝ) * bbImpl)) := by
    rw [Real.rpow_neg hs.le, ← div_eq_mul_inv, le_div_iff₀ ht]
    exact h.trans (le_max_left _ _)
  calc ‖c‖ ^ (2 * (W / w))
      ≤ (max M 0 * ‖s‖ ^ (-((w : ℝ) * bbImpl))) ^ (2 * (W / w)) :=
        pow_le_pow_left₀ (norm_nonneg _) h1 _
    _ = _ := by
      rw [mul_pow, ← Real.rpow_natCast (‖s‖ ^ _), ← Real.rpow_mul hs.le]
      congr 2
      push_cast
      linear_combination (-2 * bbImpl) * hwmImpl

def size (c : ι → X → ℂ) (wt : ι → ℕ) (P : Finset ι) (W : ℕ) : X → ℝ :=
  fun x => Real.log (∑ p ∈ P, ‖c p x‖ ^ (2 * (W / wt p)))

theorem mulLeA (σ : ℂ → X) (c : ι → X → ℂ) (wt : ι → ℕ) (P : Finset ι) (W : ℕ) (bbImpl a : ℝ)
    (hP : ∀ p ∈ P, wt p ∣ W)
    (hinImpl : ∀ᶠ s in 𝓝[≠] (0 : ℂ), ∃ p ∈ P, c p (σ s) ≠ 0)
    (hb : ∀ p, ∃ M, ∀ᶠ s in 𝓝[≠] (0 : ℂ), ‖c p (σ s)‖ * ‖s‖ ^ ((wt p : ℝ) * bbImpl) ≤ M)
    (ha : LogCondition_2 σ (size c wt P W) a) : -((W : ℝ) * bbImpl) ≤ a := by
  choose M hM using hb
  obtain ⟨c0, hc0⟩ := ha
  have hK0 : 0 < 1 + ∑ p ∈ P, (max (M p) 0) ^ (2 * (W / wt p)) :=
    add_pos_of_pos_of_nonneg one_pos
      (Finset.sum_nonneg fun p _ => pow_nonneg (le_max_right _ _) _)
  set K := 1 + ∑ p ∈ P, (max (M p) 0) ^ (2 * (W / wt p)) with hK
  have hallImpl : ∀ᶠ s in 𝓝[≠] (0 : ℂ), ∀ p ∈ P,
      ‖c p (σ s)‖ * ‖s‖ ^ ((wt p : ℝ) * bbImpl) ≤ M p :=
    (Filter.eventually_all_finset P).mpr fun p _ => hM p
  have hmainImpl : ∀ᶠ s in 𝓝[≠] (0 : ℂ), 2 * (a + W * bbImpl) * Real.log ‖s‖ ≤ Real.log K + c0 := by
    filter_upwards [hallImpl, hinImpl, hc0, eventually_mem_nhdsWithin] with s hs sinInProof_5 hscImpl hs0
    have hs0Impl : 0 < ‖s‖ := norm_pos_iff.mpr hs0
    have hupImpl : ∑ p ∈ P, ‖c p (σ s)‖ ^ (2 * (W / wt p)) ≤
        K * ‖s‖ ^ (-(2 * (W : ℝ) * bbImpl)) := by
      calc ∑ p ∈ P, ‖c p (σ s)‖ ^ (2 * (W / wt p))
          ≤ ∑ p ∈ P, (max (M p) 0) ^ (2 * (W / wt p)) * ‖s‖ ^ (-(2 * (W : ℝ) * bbImpl)) :=
            Finset.sum_le_sum fun p hp => idealEqCard _ s hs0Impl (wt p) W (hP p hp) bbImpl _ (hs p hp)
        _ ≤ K * ‖s‖ ^ (-(2 * (W : ℝ) * bbImpl)) := by
            rw [← Finset.sum_mul]
            exact mul_le_mul_of_nonneg_right (by rw [hK]; linarith)
              (Real.rpow_nonneg hs0Impl.le _)
    have hpos : 0 < ∑ p ∈ P, ‖c p (σ s)‖ ^ (2 * (W / wt p)) := by
      obtain ⟨p, hp, hNeInProof⟩ := sinInProof_5
      exact Finset.sum_pos' (fun i _ => by positivity)
        ⟨p, hp, pow_pos (norm_pos_iff.mpr hNeInProof) _⟩
    have differentiableOnEqExp := Real.log_le_log hpos hupImpl
    rw [Real.log_mul hK0.ne' (Real.rpow_pos_of_pos hs0Impl _).ne', Real.log_rpow hs0Impl] at differentiableOnEqExp
    have hc := (abs_le.mp hscImpl).1
    simp only [size] at hc
    rw [Real.log_pow] at hc
    push_cast at hc
    nlinarith
  by_contra hlt
  replace hlt := not_le.mp hlt
  have hd : a + W * bbImpl < 0 := by linarith
  have hlim : Tendsto (fun s : ℂ => Real.log ‖s‖) (𝓝[≠] 0) atBot :=
    Real.tendsto_log_nhdsGT_zero.comp tendsto_norm_nhdsNE_zero
  have logHeightLeFinrank := hlim.eventually (eventually_le_atBot ((Real.log K + c0) / (2 * (a + W * bbImpl)) - 1))
  obtain ⟨s, h1, h2⟩ := (hmainImpl.and logHeightLeFinrank).exists
  have h3 : 2 * (a + W * bbImpl) * ((Real.log K + c0) / (2 * (a + W * bbImpl)) - 1) ≤
      2 * (a + W * bbImpl) * Real.log ‖s‖ := mul_le_mul_of_nonpos_left h2 (by linarith)
  have hx : 2 * (a + W * bbImpl) * ((Real.log K + c0) / (2 * (a + W * bbImpl))) = Real.log K + c0 := by
    have hNeInProof : a + W * bbImpl ≠ 0 := hd.ne
    field_simp
  rw [mul_sub, hx] at h3
  linarith

theorem sMembership_17 {e : ℕ} {r : ℝ} (he : 0 < e) (hr : 0 < r) :
    ∀ᶠ s in 𝓝[≠] (0 : ℂ), s ∈ arithmeticInProof_5 e r := by
  have h0 : (fun s : ℂ => ‖s‖ ^ e) 0 < r := by simpa [zero_pow he.ne'] using hr
  have h1 : ∀ᶠ s in 𝓝 (0 : ℂ), ‖s‖ ^ e < r :=
    (continuous_norm.pow e).continuousAt (Iio_mem_nhds h0)
  filter_upwards [nhdsWithin_le_nhds h1, self_mem_nhdsWithin] with s hs hs0
  exact ⟨hs0, hs⟩

theorem sizeInProof_11 [TopologicalSpace X] {m : ℕ} (R : SpaceMvPolynomialIsCoveringMapOnData X m) (hm : TopologicalSpaceMvPolynomial)
    (hR : R.MvPolynomialEvalCondition) (c : ι → X → ℂ) (wt : ι → ℕ) (W : ℕ) (P : Finset ι)
    (hc : ∀ p, R.MvPolynomialEvalCondition_3 (c p)) (hz : ∀ x ∈ R.Ω, ∃ p ∈ P, c p x ≠ 0) :
    R.LinearIndependentCondition (size c wt P W) :=
  logGt R hm hR c wt W P hc hz

theorem sizeNonneg_2 [TopologicalSpace X] (hL : ModelCondition) (hE : DegreeMvPolynomialCondition) {k W E : ℕ}
    (U : SpaceMvPolynomialIsCoveringMapOnData X (k + 1)) (ψ : X → ℝ) (c : ι → X → ℂ) (wt : ι → ℕ) (P : Finset ι)
    (hU : U.IsConnectedCondition) (hψ : U.ContinuousOnClosedBallCondition ψ) (hc : ∀ p, U.MvPolynomialEvalCondition_3 (c p))
    (hP : ∀ p ∈ P, wt p ∣ W) (hz : ∀ x ∈ U.Ω, ∃ p ∈ P, c p x ≠ 0)
    (hC : ∀ C : SpaceMvPolynomialIsCoveringMapOnData X 1, C.MvPolynomialEvalCondition → (∀ f, U.MvPolynomialEvalCondition_3 f → C.MvPolynomialEvalCondition_3 f) →
      (∀ σ, C.PowerSeriesCoeffCondition σ → U.PowerSeriesCoeffCondition σ) → ValuationFrameCondition C ψ c wt E)
    (submoduleResidueField : SpaceMvPolynomialIsCoveringMapOnData X 1) (hClosureMembership : submoduleResidueField.MvPolynomialEvalCondition) (hsub : submoduleResidueField.Ω ⊆ U.Ω)
    (hp : ∀ i, submoduleResidueField.MvPolynomialEvalCondition_3 fun y => U.p y i) :
    0 ≤ submoduleResidueField.transcendentalEqFinrank (((W * (1 + E) : ℕ) : ℝ) • ψ - size c wt P W) := by
  obtain ⟨subgroupSubgroupEquiv_5, hMod, -, initInProof_2⟩ := (hE.blocks.iooNeHasDerivAt (k + 1) X U hU.1).2 1 X submoduleResidueField id hClosureMembership
    continuousOn_id (fun x hx => hsub hx) hp
  have hclImpl : ∀ p, submoduleResidueField.MvPolynomialEvalCondition_3 (c p) := fun p => hMod _ (hc p)
  have hAlgebraMapIdentity_51 : submoduleResidueField.ContinuousOnClosedBallCondition ψ := initInProof_2 ψ hψ
  have transcendentalAlgebraMap_9 : submoduleResidueField.LinearIndependentCondition (size c wt P W) :=
    sizeInProof_11 submoduleResidueField hL.detIdentityZeroLeOne hClosureMembership c wt W P hclImpl (fun x hx => hz x (hsub hx))
  have hβ : submoduleResidueField.ContinuousOnClosedBallCondition ((((W * (1 + E) : ℕ) : ℝ)) • ψ - size c wt P W) := by
    unfold SpaceMvPolynomialIsCoveringMapOnData.ContinuousOnClosedBallCondition at hAlgebraMapIdentity_51 ⊢
    exact Submodule.sub_mem _ (Submodule.smul_mem _ _ hAlgebraMapIdentity_51) (Submodule.subset_span transcendentalAlgebraMap_9)
  obtain ⟨m, hTopIdentity_59, e, σ, r, shrinkInProof⟩ := hL.topIdentity X submoduleResidueField hClosureMembership
  obtain ⟨b, v, hsum, hbv⟩ :=
    hC submoduleResidueField hClosureMembership (fun f hf => hMod f hf) (fun σ hσ => subgroupSubgroupEquiv_5 σ hσ) m hTopIdentity_59 e σ r shrinkInProof
  obtain ⟨-, -, -, e4, e5, -, -⟩ := hL.sliceInProof_2 X submoduleResidueField m hTopIdentity_59 e σ r hClosureMembership shrinkInProof
  choose a ha using fun i => e4 (size c wt P W) i (Submodule.subset_span transcendentalAlgebraMap_9)
  have hgeImpl : ∀ i, -((W : ℝ) * (b i + v i)) ≤ a i := by
    intro i
    obtain ⟨he, -, -, hmem⟩ := shrinkInProof.2.2.1 i
    refine mulLeA (σ i) c wt P W (b i + v i) (a i) hP ?_ (hbv i).2.2 (ha i)
    filter_upwards [sMembership_17 he shrinkInProof.1] with s hs
    exact hz _ (hsub (hmem s hs).1)
  have hcont := ((hL.detIdentityZeroLeOne 1 X submoduleResidueField hClosureMembership).2.2.2.2.2.2.2.2 _ hβ).1
  have hdegImpl := e5 _ (fun i => (((W * (1 + E) : ℕ) : ℝ)) * (-b i) - a i) hcont
    (fun i => andMono_2 _ (hbv i).2.1 (ha i))
  rw [(hL.degree X submoduleResidueField hClosureMembership).1 _ _ hdegImpl]
  have h1 : ∑ i, (-((W : ℝ) * (b i + v i))) ≤ ∑ i, a i := Finset.sum_le_sum fun i _ => hgeImpl i
  have e1 : ∑ i, ((((W * (1 + E) : ℕ) : ℝ)) * (-b i) - a i) =
      -((((W * (1 + E) : ℕ) : ℝ)) * ∑ i, b i) - ∑ i, a i := by
    rw [Finset.sum_sub_distrib, Finset.mul_sum]; simp [mul_neg]
  have e2 : ∑ i, (-((W : ℝ) * (b i + v i))) = -((W : ℝ) * ∑ i, b i) - W * ∑ i, v i := by
    rw [Finset.sum_neg_distrib, ← Finset.mul_sum, Finset.sum_add_distrib]; ring
  have hWt : (((W * (1 + E) : ℕ) : ℝ)) = W * (1 + (E : ℝ)) := by
    simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  have hPolynomialGtAlgebraMap : (0 : ℝ) ≤ W := Nat.cast_nonneg _
  have h2 := mul_le_mul_of_nonneg_left hsum hPolynomialGtAlgebraMap
  rw [e1, hWt]
  rw [e2] at h1
  nlinarith

theorem sizeNonneg_3 [TopologicalSpace X] (hL : ModelCondition) (hE : DegreeMvPolynomialCondition) {k W E : ℕ}
    (U : SpaceMvPolynomialIsCoveringMapOnData X (k + 1)) (ψ : X → ℝ) (c : ι → X → ℂ) (wt : ι → ℕ) (P : Finset ι)
    (hU : U.IsConnectedCondition) (hψ : U.ContinuousOnClosedBallCondition ψ) (hc : ∀ p, U.MvPolynomialEvalCondition_3 (c p))
    (hP : ∀ p ∈ P, wt p ∣ W) (hz : ∀ x ∈ U.Ω, ∃ p ∈ P, c p x ≠ 0)
    (hC : ∀ C : SpaceMvPolynomialIsCoveringMapOnData X 1, C.MvPolynomialEvalCondition → (∀ f, U.MvPolynomialEvalCondition_3 f → C.MvPolynomialEvalCondition_3 f) →
      (∀ σ, C.PowerSeriesCoeffCondition σ → U.PowerSeriesCoeffCondition σ) → ValuationFrameCondition C ψ c wt E)
    (V : SpaceMvPolynomialIsCoveringMapOnData X (k + 1)) (J : X → ℂ) (hV : U.CoeffCondition_4 V J) :
    0 ≤ V.sSupEvalIdentity (((W * (1 + E) : ℕ) : ℝ) • ψ - size c wt P W) := by
  unfold SpaceMvPolynomialIsCoveringMapOnData.sSupEvalIdentity
  apply Real.sSup_nonneg
  intro b hb
  have hb' : ∀ᶠ L in evalIdentity_9 k,
      (V.aevalNeIdeal L).transcendentalEqFinrank ((((W * (1 + E) : ℕ) : ℝ)) • ψ - size c wt P W) = b := hb
  obtain ⟨hVs, -, ⟨h, -, mvPowerSeriesPderiv, -⟩, hEquivFin_2, -⟩ := hV
  have hLogBound_36 := (hL.line k).2.2.2.2.2 X V hVs
  have := (hL.line k).1
  obtain ⟨L, hLbImpl, hBaseChangeIdentity_2, -, -, hLLeM, -⟩ := (hb'.and hLogBound_36).exists
  rw [← hLbImpl]
  have measurableSetInProof_34 : ∀ i, U.MvPolynomialEvalCondition_3 fun x => U.p x i := fun i => by
    simpa using (hL.detIdentityZeroLeOne (k + 1) X U hU.1).1 (MvPolynomial.X i)
  refine sizeNonneg_2 hL hE U ψ c wt P hU hψ hc hP hz hC (V.aevalNeIdeal L) hBaseChangeIdentity_2 ?_ ?_
  · intro x hx
    have hx' : x ∈ V.Ω := hx.1
    rw [mvPowerSeriesPderiv] at hx'
    exact hx'.1
  · intro i
    exact hLLeM _ (hEquivFin_2 _ (measurableSetInProof_34 i))

theorem powDvdIdeal [TopologicalSpace X] (hL : ModelCondition) {k W E : ℕ}
    (U : SpaceMvPolynomialIsCoveringMapOnData X (k + 1)) (ψ : X → ℝ) (c : ι → X → ℂ) (wt : ι → ℕ) (P : Finset ι)
    (hU : U.IsConnectedCondition) (hψ : U.ContinuousOnClosedBallCondition ψ) (hc : ∀ p, U.MvPolynomialEvalCondition_3 (c p))
    (hz : ∀ x ∈ U.Ω, ∃ p ∈ P, c p x ≠ 0) :
    U.ContinuousOnClosedBallCondition ((((W * (1 + E) : ℕ) : ℝ)) • ψ - size c wt P W) := by
  have transcendentalAlgebraMap_9 := sizeInProof_11 U hL.detIdentityZeroLeOne hU.1 c wt W P hc hz
  unfold SpaceMvPolynomialIsCoveringMapOnData.ContinuousOnClosedBallCondition at hψ ⊢
  exact Submodule.sub_mem _ (Submodule.smul_mem _ _ hψ) (Submodule.subset_span transcendentalAlgebraMap_9)

end containsSpecialLinear_3

theorem containsSpecialLinear_3 : ContainsSpecialLinearCondition_6 := by
  intro hL hE k W E X ι _ U ψ c wt P hU hψ hc _ hP hz hC ε hε
  rw [← Nat.cast_smul_eq_nsmul ℝ (W * (1 + E)) ψ]
  exact hE.blocks.dual k X U _ hU (containsSpecialLinear_3.powDvdIdeal (E := E) hL U ψ c wt P hU hψ hc hz)
    (Or.inr fun V J hV =>
      containsSpecialLinear_3.sizeNonneg_3 hL hE U ψ c wt P hU hψ hc hP hz hC V J hV) ε hε

end Arithmetic.MilnorWood.MarkedCurves.CardNatAbsCondition
