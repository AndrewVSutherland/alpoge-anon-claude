import P.NumberFieldHouses.WeightedWittVectors.SubfieldMemSubmodule
import P.NumberFieldHouses.WeightedWittVectors.Bottom2
import P.NumberFieldHouses.WeightedWittVectors.WittVectorIdentity
import P.NumberFieldHouses.WeightedWittVectors.DepAevalIdentity
import P.NumberFieldHouses.WeightedWittVectors.DepSubmodule
import P.NumberFieldHouses.WeightedWittVectors.SupportNonemptyWeightedHomogeneous
import P.NumberFieldHouses.WeightedWittVectors.HRootZeroMem

noncomputable section
namespace Arithmetic.Flat.One
open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial NumberField modularFormCard Arithmetic.AllDegreesForm
open Arithmetic.BinaryForms
open Arithmetic.BinaryForms.WittVectorWeights (supportFilter depInProof_2)
open ArithmeticProofFramework.ResidueGeometry (PrimeFieldClosure)

namespace PrimeSubfieldCondition_9

section NumberFieldLogHeightCondition

theorem subBound_2 {r : ℕ} (f : FrameTopSideSideData r) (s l m : ℕ) (hg : 0 < f.mvPolynomialInProof_4 s l m) :
    (f.mvPolynomialInProof_4 s l m : ℝ) ≤ (submoduleInProof_26 m : ℝ) * (((f.e : ℝ) - 1) * l - s * f.e) - (f.e + m + 1) := by
  unfold FrameTopSideSideData.mvPolynomialInProof_4 at hg ⊢
  have h1 : f.e + m + 1 ≤ submoduleInProof_26 m * ((f.e - 1) * l - s * f.e) := by omega
  have h2 : s * f.e ≤ (f.e - 1) * l := by
    by_contra h
    rw [Nat.sub_eq_zero_of_le (by omega), mul_zero] at h1
    omega
  have he : 1 ≤ f.e := by
    by_contra h
    rw [show f.e = 0 by omega] at h2 h1
    simp at h1
  rw [Nat.cast_sub h1, Nat.cast_mul, Nat.cast_sub h2, Nat.cast_mul, Nat.cast_mul, Nat.cast_sub he]
  push_cast
  linarith

theorem oneLePow_45 {r : ℕ} (hr : 1 ≤ r) (f : FrameTopSideSideData r) : 1 ≤ f.e ∧ f.e ≤ r ^ 2 := by
  rcases f with ⟨j, _ | i⟩
  · simp only [FrameTopSideSideData.e, Option.elim]
    exact ⟨hr, by nlinarith⟩
  · simp only [FrameTopSideSideData.e, Option.elim]
    exact ⟨by omega, i.2⟩

end NumberFieldLogHeightCondition

section Ring
variable {p : ℕ} [Fact p.Prime] {ι : Type} {m : ℕ}

theorem mulMemDep_2 {I : Submodule (PrimeFieldClosure p) (idealMvPowerSeries (PrimeFieldClosure p) (truncateInProof ι m))} {a b : ℝ} {x H : idealMvPowerSeries (PrimeFieldClosure p) (truncateInProof ι m)}
    (hx : x ∈ I * submoduleDep p (truncateInProof ι m) (PrimeFieldClosure p) 1 a) (hH : H ∈ submoduleDep p (truncateInProof ι m) (PrimeFieldClosure p) 1 b) :
    H * x ∈ I * submoduleDep p (truncateInProof ι m) (PrimeFieldClosure p) 1 (a + b) := by
  refine Submodule.mul_induction_on hx (fun i hi n hn => ?_) (fun x y hx hy => ?_)
  · rw [mul_left_comm]
    exact Submodule.mul_mem_mul hi (by rw [add_comm]; exact mulMemDep hH hn)
  · rw [mul_add]
    exact add_mem hx hy

theorem mvPolynomialEqGrpOver_3 (y : ι) (C : ℕ) :
    mvPolynomialSubfield p (m + 1) (X y ^ C : MvPolynomial ι ℤ) = grpOver p (truncateInProof ι m) (PrimeFieldClosure p) (X y) ^ C := by
  simp [mvPolynomialSubfield, map_pow]

theorem depIdentity_4 (y : ι) :
    grpOver p (truncateInProof ι m) (PrimeFieldClosure p) (X y) = (aevalIdentity p (truncateInProof ι m) (PrimeFieldClosure p) y).coeff 0 ^ p ^ m := by
  simp [grpOver, truncateInProof]

end Ring

section Part
variable {p : ℕ} [Fact p.Prime] {r s l m k : ℕ}

theorem coeffEqSupport_2 {N₀ D : ℕ} (hN : N₀ ≤ p ^ m * D) :
    ((p ^ m * D - N₀ : ℕ) : ℝ) / p ^ m + (N₀ : ℝ) / p ^ m = D := by
  have hp0 : (0 : ℝ) < (p : ℝ) ^ m := pow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) m
  rw [Nat.cast_sub hN, ← add_div]
  push_cast
  field_simp
  ring

theorem expBoundGtInr (hr : 1 ≤ r) (f : FrameTopSideSideData r) (hk : 4 * (r ^ 2 + 2) * submoduleMaxBeta_4 s l m + 1 ≤ k)
    (P : idealMvPowerSeries (PrimeFieldClosure p) (depInProof 2 (m + 1))) (N₀ : ℕ)
    (hP : P ∈ submoduleInProof_78 p (PrimeFieldClosure p) m (fun j => (pNeNatDegree j : WittVectorSubfieldCarrier p)) (r ^ 2) l (submoduleInProof_26 m) s)
    (hhom : P.IsWeightedHomogeneous (depInProof_2 p (depInProof 2 (m + 1))) N₀) :
    InfinitePlaceFinitePlaceCondition p (m + 1) k FrameTopSideSideData.hNeBoundedDegree (expBound r) (X (.inr (f, 2)) ^ submoduleMaxBeta_4 s l m)
      (fun _ : Unit => X (.inr (f, 0)) ^ f.mvPolynomialInProof_4 s l m) (fun _ => f.mvPolynomialInProof_4 s l m * f.expBound 0) Finset.univ
      (totalDegreeNatDegree s l m + submoduleMaxBeta_4 s l m * f.expBound 2)
      (ev (PrimeFieldClosure p) (depInProof 2 (m + 1)) (fun i => aevalIdentity p (fun _ : IhCases r => m + 1) (PrimeFieldClosure p) (.inl i)) P) := by
  classical
  haveI : CharP (PrimeFieldClosure p) p := charP_of_injective_algebraMap (algebraMap (ZMod p) _).injective p
  have hp0 : (0 : ℝ) < (p : ℝ) ^ m := pow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) m
  obtain ⟨he1, torsionPoints_2⟩ := oneLePow_45 hr f
  by_cases hP0 : P = 0
  · subst hP0
    rw [InfinitePlaceFinitePlaceCondition, map_zero, mul_zero]
    exact zero_mem _
  have hPdeg : P ∈ submoduleDep p _ (PrimeFieldClosure p) 1 (totalDegreeNatDegree s l m : ℝ) := by
    have h := (Submodule.mem_inf.1 hP).1
    have he : (2 * ((submoduleInProof_26 m : ℝ) * ((l : ℝ) + s))) = (totalDegreeNatDegree s l m : ℝ) := by
      unfold totalDegreeNatDegree
      push_cast
      ring
    rwa [he] at h
  have hframe : P ∈ submoduleInProof_85 p (PrimeFieldClosure p) m (pNeNatDegree f.1 : WittVectorSubfieldCarrier p) f.e
      ((submoduleInProof_26 m : ℝ) * (((f.e : ℝ) - 1) * l - s * f.e)) := by
    have h := (Submodule.mem_inf.1 hP).2
    simp only [Submodule.mem_iInf] at h
    exact h f.1 f.e he1 torsionPoints_2
  obtain ⟨hMvPolynomialEqZero_2, hdInProof⟩ := Arithmetic.AllDegreesForm.BinaryForms.WittVectorWeights.PrimeCharPCondition_22.powBoundInProof_138 hhom
  have hN : N₀ ≤ p ^ m * totalDegreeNatDegree s l m := hdInProof _ hP0 hPdeg
  have hW := Arithmetic.BinaryForms.WittVectorWeights.depLam
  obtain ⟨w, hw1, hw2Impl⟩ := existsWittVectorTruncate (K := PrimeFieldClosure p) (ι := IhCases r) (m := m) Arithmetic.BinaryForms.WittVectorWeights.depArithmetic
    (aevalIdentity p (truncateInProof (IhCases r) m) (PrimeFieldClosure p) (.inr (f, 2)))
  set c := (aevalIdentity p (truncateInProof (IhCases r) m) (PrimeFieldClosure p) (.inr (f, 2))).coeff 0 ^ (m + 1) with hCEqAdd
  set θ : WittVector p (PrimeFieldClosure p) := (pNeNatDegree f.1 : WittVectorSubfieldCarrier p) with hθ
  set L := WittVector.teichmuller p c * aevalIdentity p (truncateInProof (IhCases r) m) (PrimeFieldClosure p) (.inl 0) with hLdef
  set U := aevalIdentity p (truncateInProof (IhCases r) m) (PrimeFieldClosure p) (.inr (f, 1)) * w with hUdef
  set x : Pt p (Fin 2) (ExpSymSubmoduleValuationSubringData p (m + 1) (IhCases r)) :=
    ![L, WittVector.map C θ * L + aevalIdentity p (truncateInProof (IhCases r) m) (PrimeFieldClosure p) (.inr (f, 0)) ^ f.e * U] with hxdef
  set e : Pt p (Fin 2) (ExpSymSubmoduleValuationSubringData p (m + 1) (IhCases r)) := ![0, Flat.symbol p (m + 1) f.hNeBoundedDegree * w] with hedef
  have evalEqNatDegree : c ^ N₀ * ev (PrimeFieldClosure p) (depInProof 2 (m + 1)) (fun i => aevalIdentity p (fun _ : IhCases r => m + 1) (PrimeFieldClosure p) (.inl i)) P =
      ev (PrimeFieldClosure p) (depInProof 2 (m + 1)) (x + e) P := by
    rw [← Arithmetic.BinaryForms.WittVectorWeights.depAevalIdentity_2 p (PrimeFieldClosure p) (depInProof 2 (m + 1)) _
      (fun i => aevalIdentity p (fun _ : IhCases r => m + 1) (PrimeFieldClosure p) (.inl i)) c N₀ P hhom]
    refine congrArg (fun g => g P) (evalIdentity_5 (K := PrimeFieldClosure p) (dep := depInProof 2 (m + 1))
      (z := fun i => WittVector.teichmuller p c * aevalIdentity p (fun _ : IhCases r => m + 1) (PrimeFieldClosure p) (.inl i))
      (z' := x + e) ?_)
    refine Fin.forall_fin_two.2 ⟨?_, ?_⟩
    · simp only [x, e, L, Pi.add_apply, Matrix.cons_val_zero, add_zero]
    · have hs := wittVectorIdentity_111 (p := p) (m := m) f w hw1
      simp only [x, e, Pi.add_apply, Matrix.cons_val_one, Matrix.cons_val_zero]
      rw [show depInProof 2 (m + 1) 1 = m + 1 from rfl]
      refine hs.trans (congrArg (WittVector.truncate (m + 1)) ?_)
      simp only [L, U, θ]
      ring
  have hpowImpl : mvPolynomialSubfield p (m + 1) (X (.inr (f, 2)) ^ submoduleMaxBeta_4 s l m : MvPolynomial (IhCases r) ℤ) =
      c ^ (p ^ m * totalDegreeNatDegree s l m - N₀) * c ^ N₀ := by
    rw [mvPolynomialEqGrpOver_3, depIdentity_4, ← pow_add, Nat.sub_add_cancel hN, hCEqAdd, ← pow_mul, ← pow_mul]
    congr 1
    unfold submoduleMaxBeta_4
    ring
  have hptImpl : ∀ (ω : IhCases r → ℝ), (∀ l, 0 ≤ ω l) → ∀ Λ : ℝ,
      (m + 1) * ω (.inr (f, 2)) + ω (.inl 0) ≤ Λ →
      f.e * ω (.inr (f, 0)) + ω (.inr (f, 1)) + m * ω (.inr (f, 2)) ≤ Λ →
      ω (.inr (f, 2)) + max (ω (.inl 1)) (ω (.inl 0)) + m * ω (.inr (f, 2)) ≤ Λ →
      c ∈ submoduleDep p (truncateInProof (IhCases r) m) (PrimeFieldClosure p) ω ((m + 1) * ω (.inr (f, 2)) / p ^ m) ∧
      CoeffSubmoduleDepCondition p (PrimeFieldClosure p) (IhCases r) m ω Λ L ∧ CoeffSubmoduleDepCondition p (PrimeFieldClosure p) (IhCases r) m ω Λ (x 1) ∧
      CoeffSubmoduleDepCondition p (PrimeFieldClosure p) (IhCases r) m ω Λ (e 1) := by
    intro ω hω Λ hL hY hZImpl
    have hn := CoeffSubmoduleDepCondition.aevalIdentity (p := p) (K := PrimeFieldClosure p) (m := m) hW hω (.inr (f, 2))
    have hPart := hw2Impl ω _ (hω _) hω hn
    have hc : c ∈ submoduleDep p (truncateInProof (IhCases r) m) (PrimeFieldClosure p) ω ((m + 1) * ω (.inr (f, 2)) / p ^ m) := by
      have := powMemDep hn.hahnSeriesEqPowerSeries (m + 1)
      rw [mul_div_assoc]
      push_cast at this
      exact this
    have h0 := hω (.inr (f, 2))
    have hm0 : 0 ≤ (m : ℝ) * ω (.inr (f, 2)) := mul_nonneg (Nat.cast_nonneg _) h0
    have hc1 : 0 ≤ ((m : ℝ) + 1) * ω (.inr (f, 2)) := by positivity
    have hLc := (CoeffSubmoduleDepCondition.lamWittVector hW hω hc1 hc).mul hW hω hc1 (hω _) (CoeffSubmoduleDepCondition.aevalIdentity hW hω (.inl 0))
    have hSubLeMul := (CoeffSubmoduleDepCondition.aevalIdentity (p := p) (K := PrimeFieldClosure p) (m := m) hW hω (.inr (f, 0))).pow hW hω (hω _) f.e
    have hUc := (CoeffSubmoduleDepCondition.aevalIdentity (p := p) (K := PrimeFieldClosure p) (m := m) hW hω (.inr (f, 1))).mul hW hω (hω _) hm0 hPart
    have hIdealIdentity_6 : 0 ≤ (f.e : ℝ) * ω (.inr (f, 0)) := mul_nonneg (Nat.cast_nonneg _) (hω _)
    have hY' := hSubLeMul.mul hW hω hIdealIdentity_6 (add_nonneg (hω _) hm0) hUc
    have hIsIntegralIdentity_4 := (CoeffSubmoduleDepCondition.const (ι := IhCases r) (m := m) hW hω θ).mul hW hω le_rfl (add_nonneg hc1 (hω _)) hLc
    have hx1 := hIsIntegralIdentity_4.add hW hω (add_nonneg le_rfl (add_nonneg hc1 (hω _))) (add_nonneg hIdealIdentity_6 (add_nonneg (hω _) hm0)) hY'
    have resInProof_20 := (CoeffSubmoduleDepCondition.const (ι := IhCases r) (m := m) hW hω θ).mul hW hω le_rfl (hω _)
      (CoeffSubmoduleDepCondition.aevalIdentity hW hω (.inl 0))
    have hlinImpl := (CoeffSubmoduleDepCondition.aevalIdentity (p := p) (K := PrimeFieldClosure p) (m := m) hW hω (.inl 1)).intermediateFieldGt hW hω (hω _) (add_nonneg le_rfl (hω _)) resInProof_20
    have hnl := hn.mul hW hω (hω _) (le_max_of_le_left (hω _)) hlinImpl
    have hYE := hSubLeMul.mul hW hω hIdealIdentity_6 (hω _) (CoeffSubmoduleDepCondition.aevalIdentity hW hω (.inr (f, 1)))
    have hZ' := (hnl.intermediateFieldGt hW hω (add_nonneg (hω _) (le_max_of_le_left (hω _))) (add_nonneg hIdealIdentity_6 (hω _)) hYE).mul hW hω
      (le_max_of_le_right (add_nonneg hIdealIdentity_6 (hω _))) hm0 hPart
    simp only [zero_add] at hx1 hZ'
    refine ⟨hc, hLc.mono (by linarith), hx1.mono (max_le (by linarith) (by linarith)), ?_⟩
    have hZImpl_2 : CoeffSubmoduleDepCondition p (PrimeFieldClosure p) (IhCases r) m ω Λ (Flat.symbol p (m + 1) f.hNeBoundedDegree * w) := by
      rw [flatEqAevalIdentity, ← map_intCast (WittVector.map (p := p) (C : PrimeFieldClosure p →+* ExpSymSubmoduleValuationSubringData p (m + 1) (IhCases r))) (pNeNatDegree f.1)]
      refine hZ'.mono ?_
      have h1 : max (ω (.inr (f, 2)) + max (ω (.inl 1)) (ω (.inl 0)))
          ((f.e : ℝ) * ω (.inr (f, 0)) + ω (.inr (f, 1))) ≤ Λ - m * ω (.inr (f, 2)) :=
        max_le (by linarith) (by linarith)
      linarith
    exact hZImpl_2
  have hX := coeffEqSupport_2 (p := p) (m := m) hN
  have hClosedBallMembership : 0 ≤ ((p ^ m * totalDegreeNatDegree s l m - N₀ : ℕ) : ℝ) / p ^ m := by positivity
  have hY0Impl : 0 ≤ (N₀ : ℝ) / p ^ m := by positivity
  have hA1 : f.e + 2 * m + 2 ≤ 4 * (r ^ 2 + 2) * (m + 1) := by nlinarith [torsionPoints_2]
  have hk1Impl : ((f.e + 2 * m + 2 : ℕ) : ℝ) * totalDegreeNatDegree s l m ≤ k := by
    have h := Nat.mul_le_mul_right (totalDegreeNatDegree s l m) hA1
    have h' : 4 * (r ^ 2 + 2) * (m + 1) * totalDegreeNatDegree s l m = 4 * (r ^ 2 + 2) * submoduleMaxBeta_4 s l m := by
      unfold submoduleMaxBeta_4
      ring
    exact_mod_cast (show (f.e + 2 * m + 2) * totalDegreeNatDegree s l m ≤ k by omega)
  push_cast at hk1Impl
  have hD0 : (0 : ℝ) ≤ totalDegreeNatDegree s l m := Nat.cast_nonneg _
  have honeImpl : ∀ l : IhCases r, (0 : ℝ) ≤ (1 : IhCases r → ℝ) l := fun _ => zero_le_one
  obtain ⟨hc1, hL1Impl, hPowEqLeTrans_31, hZ1⟩ := hptImpl 1 honeImpl (f.e + m + 2)
    (by simp only [Pi.one_apply, mul_one]; linarith) (by simp only [Pi.one_apply, mul_one]; linarith)
    (by simp only [Pi.one_apply, mul_one, max_self]; linarith)
  have hrel : (f.e : ℝ) * f.expBound 0 + f.expBound 1 = f.expBound 2 + 1 := by exact_mod_cast expBoundIdentity_4 f
  have hwt : ∀ l : IhCases r, (0 : ℝ) ≤ (expBound r l : ℝ) := fun _ => Nat.cast_nonneg _
  obtain ⟨algebraMapInProof_149, primeFactorsInProof_7, hHouse_8, hPointIdentity⟩ := hptImpl (fun l => (expBound r l : ℝ)) hwt ((m + 1) * f.expBound 2 + 1)
    (by simp only [expBound, Sum.elim_inl, Sum.elim_inr]; push_cast; linarith)
    (by simp only [expBound, Sum.elim_inl, Sum.elim_inr]; linarith)
    (by simp only [expBound, Sum.elim_inl, Sum.elim_inr, max_self]; push_cast; linarith)
  have hDegreeEqWithBot : ∀ (ω : IhCases r → ℝ), (∀ l, 0 ≤ ω l) → ∀ Λ : ℝ, 0 ≤ Λ →
      c ∈ submoduleDep p (truncateInProof (IhCases r) m) (PrimeFieldClosure p) ω ((m + 1) * ω (.inr (f, 2)) / p ^ m) →
      CoeffSubmoduleDepCondition p (PrimeFieldClosure p) (IhCases r) m ω Λ L → CoeffSubmoduleDepCondition p (PrimeFieldClosure p) (IhCases r) m ω Λ (x 1) →
      CoeffSubmoduleDepCondition p (PrimeFieldClosure p) (IhCases r) m ω Λ (e 1) →
      c ^ (p ^ m * totalDegreeNatDegree s l m - N₀) * supportFilter p (PrimeFieldClosure p) m P x e ∈ submoduleDep p (truncateInProof (IhCases r) m) (PrimeFieldClosure p) ω
        ((p ^ m * totalDegreeNatDegree s l m - N₀ : ℕ) * ((m + 1) * ω (.inr (f, 2)) / p ^ m) + Λ * ((N₀ : ℝ) / p ^ m)) := by
    intro ω hω Λ hΛ hc hL hx1 he1
    have hlowImpl := Arithmetic.BinaryForms.WittVectorWeights.depSubmodule p (PrimeFieldClosure p) (truncateInProof (IhCases r) m) m ω P x e Λ _ hΛ hω ?_ hMvPolynomialEqZero_2
    · exact mulMemDep (powMemDep hc _) hlowImpl
    · intro i j hj
      fin_cases i
      · refine ⟨hL j hj, ?_⟩
        show (e 0).coeff j ∈ _
        rw [show e 0 = 0 from rfl, WittVector.zero_coeff]
        exact zero_mem _
      · exact ⟨hx1 j hj, he1 j hj⟩
  obtain ⟨R, hR⟩ : ∃ R, supportFilter p (PrimeFieldClosure p) m P x e =
      grpOver p (truncateInProof (IhCases r) m) (PrimeFieldClosure p) (X (.inr (f, 0))) ^ f.mvPolynomialInProof_4 s l m * R := by
    by_cases hg : 0 < f.mvPolynomialInProof_4 s l m
    · have h := supportFilterEqGrpOver (K := PrimeFieldClosure p) (ι := IhCases r) (m := m) θ f.e
        ((submoduleInProof_26 m : ℝ) * (((f.e : ℝ) - 1) * l - s * f.e)) P (.inr (f, 0)) L U e (f.mvPolynomialInProof_4 s l m) hframe
        (subBound_2 f s l m hg)
      rw [hxdef]
      exact h
    · exact ⟨supportFilter p (PrimeFieldClosure p) m P x e, by rw [show f.mvPolynomialInProof_4 s l m = 0 by omega, pow_zero, one_mul]⟩
  have hQeq : c ^ (p ^ m * totalDegreeNatDegree s l m - N₀) * supportFilter p (PrimeFieldClosure p) m P x e =
      grpOver p (truncateInProof (IhCases r) m) (PrimeFieldClosure p) (X (.inr (f, 0))) ^ f.mvPolynomialInProof_4 s l m *
        (c ^ (p ^ m * totalDegreeNatDegree s l m - N₀) * R) := by
    rw [hR]
    ring
  have hR1 : c ^ (p ^ m * totalDegreeNatDegree s l m - N₀) * R ∈ submoduleDep p (truncateInProof (IhCases r) m) (PrimeFieldClosure p) 1 (k : ℝ) := by
    have hq0Impl := hDegreeEqWithBot 1 honeImpl ((f.e : ℝ) + m + 2) (by positivity) hc1
    have hq1Impl := hq0Impl hL1Impl
    have hq2Impl := hq1Impl hPowEqLeTrans_31
    have hq3 := hq2Impl hZ1
    have h := rMemSubmoduleDep_4 (K := PrimeFieldClosure p) (ι := IhCases r) (m := m) (.inr (f, 0)) (f.mvPolynomialInProof_4 s l m) 1 _ hQeq hq3
    refine depBound h ?_
    simp only [Pi.one_apply, mul_one]
    have hg0 : (0 : ℝ) ≤ f.mvPolynomialInProof_4 s l m := Nat.cast_nonneg _
    have hsplit : ((p ^ m * totalDegreeNatDegree s l m - N₀ : ℕ) : ℝ) * ((m + 1) / p ^ m) =
        (m + 1) * (((p ^ m * totalDegreeNatDegree s l m - N₀ : ℕ) : ℝ) / p ^ m) := by ring
    rw [hsplit]
    have key : ((m : ℝ) + 1) * (((p ^ m * totalDegreeNatDegree s l m - N₀ : ℕ) : ℝ) / p ^ m) +
        ((f.e : ℝ) + m + 2) * ((N₀ : ℝ) / p ^ m) ≤ k := by
      have h1 : ((m : ℝ) + 1) * (((p ^ m * totalDegreeNatDegree s l m - N₀ : ℕ) : ℝ) / p ^ m) +
          ((f.e : ℝ) + m + 2) * ((N₀ : ℝ) / p ^ m) ≤ ((f.e : ℝ) + 2 * m + 2) *
            ((((p ^ m * totalDegreeNatDegree s l m - N₀ : ℕ) : ℝ) / p ^ m) + (N₀ : ℝ) / p ^ m) := by
        nlinarith [mul_nonneg (by positivity : (0 : ℝ) ≤ (f.e : ℝ) + m + 1) hClosedBallMembership,
          mul_nonneg (Nat.cast_nonneg m : (0 : ℝ) ≤ m) hY0Impl]
      rw [hX] at h1
      linarith
    linarith
  have hIsWeightedHomogeneousGtOne : c ^ (p ^ m * totalDegreeNatDegree s l m - N₀) * R ∈ submoduleDep p (truncateInProof (IhCases r) m) (PrimeFieldClosure p)
      (fun l => (expBound r l : ℝ)) (((totalDegreeNatDegree s l m + submoduleMaxBeta_4 s l m * f.expBound 2 : ℕ) : ℝ) -
        ((f.mvPolynomialInProof_4 s l m * f.expBound 0 : ℕ) : ℝ)) := by
    have h := rMemSubmoduleDep_4 (K := PrimeFieldClosure p) (ι := IhCases r) (m := m) (.inr (f, 0)) (f.mvPolynomialInProof_4 s l m) (fun l => (expBound r l : ℝ)) _ hQeq
      (hDegreeEqWithBot _ hwt (((m : ℝ) + 1) * f.expBound 2 + 1) (by positivity) algebraMapInProof_149 primeFactorsInProof_7 hHouse_8 hPointIdentity)
    refine depBound h ?_
    simp only [expBound, Sum.elim_inr]
    have hsplit : ((p ^ m * totalDegreeNatDegree s l m - N₀ : ℕ) : ℝ) * ((m + 1) * (f.expBound 2 : ℝ) / p ^ m) =
        (m + 1) * f.expBound 2 * (((p ^ m * totalDegreeNatDegree s l m - N₀ : ℕ) : ℝ) / p ^ m) := by ring
    rw [hsplit]
    unfold submoduleMaxBeta_4
    push_cast
    have hw2Impl_2 : (0 : ℝ) ≤ f.expBound 2 := Nat.cast_nonneg _
    have key : ((m : ℝ) + 1) * f.expBound 2 * (((p ^ m * totalDegreeNatDegree s l m - N₀ : ℕ) : ℝ) / p ^ m) +
        (((m : ℝ) + 1) * f.expBound 2 + 1) * ((N₀ : ℝ) / p ^ m) ≤
          totalDegreeNatDegree s l m + (m + 1) * totalDegreeNatDegree s l m * f.expBound 2 := by
      have h1 : ((m : ℝ) + 1) * f.expBound 2 * (((p ^ m * totalDegreeNatDegree s l m - N₀ : ℕ) : ℝ) / p ^ m) +
          (((m : ℝ) + 1) * f.expBound 2 + 1) * ((N₀ : ℝ) / p ^ m) =
            ((m : ℝ) + 1) * f.expBound 2 * ((((p ^ m * totalDegreeNatDegree s l m - N₀ : ℕ) : ℝ) / p ^ m) +
              (N₀ : ℝ) / p ^ m) + (N₀ : ℝ) / p ^ m := by ring
      rw [h1, hX]
      nlinarith
    linarith
  have hValueEqZero_19 : ((N₀ : ℝ) / p ^ m) ≤ k := by
    have h1 : (totalDegreeNatDegree s l m : ℝ) ≤ ((f.e : ℝ) + 2 * m + 2) * totalDegreeNatDegree s l m := by nlinarith
    linarith
  have hw1Impl : ∀ j ≤ m, w.coeff j ∈ submoduleDep p (truncateInProof (IhCases r) m) (PrimeFieldClosure p) 1 ((m : ℝ) * p ^ j / p ^ m) := by
    have h := hw2Impl 1 1 zero_le_one honeImpl
      (by simpa using CoeffSubmoduleDepCondition.aevalIdentity (p := p) (K := PrimeFieldClosure p) (m := m) hW honeImpl (.inr (f, 2)))
    intro j hj
    simpa using h j hj
  have hCoeffBound_3 : ∀ i, ∀ j ≤ m, (x i).coeff j ∈
      submoduleDep p (truncateInProof (IhCases r) m) (PrimeFieldClosure p) 1 (((f.e : ℝ) + m + 2) * p ^ j / p ^ m) := by
    intro i
    fin_cases i
    · exact hL1Impl
    · exact hPowEqLeTrans_31
  have hH := subfieldMemSubmodule_2 (p := p) (ι := IhCases r) (κ := FrameTopSideSideData r) (m := m) (k := k) FrameTopSideSideData.hNeBoundedDegree f P x w
    ((N₀ : ℝ) / p ^ m) ((f.e : ℝ) + m + 2) (m : ℝ) hMvPolynomialEqZero_2 hValueEqZero_19 (by positivity) (by positivity) hCoeffBound_3 hw1Impl
  have hPart_4 : c ^ (p ^ m * totalDegreeNatDegree s l m - N₀) *
      (ev (PrimeFieldClosure p) (depInProof 2 (m + 1)) (x + e) P - supportFilter p (PrimeFieldClosure p) m P x e) ∈
        submoduleInProof_57 p (m + 1) k FrameTopSideSideData.hNeBoundedDegree := by
    have h := mulMemDep_2 hH (powMemDep hc1 (p ^ m * totalDegreeNatDegree s l m - N₀))
    refine SetLike.le_def.1 (mul_le_mul' le_rfl fun z hz => depBound hz ?_) h
    simp only [Pi.one_apply, mul_one]
    have hsplit : ((p ^ m * totalDegreeNatDegree s l m - N₀ : ℕ) : ℝ) * ((m + 1) / p ^ m) =
        (m + 1) * (((p ^ m * totalDegreeNatDegree s l m - N₀ : ℕ) : ℝ) / p ^ m) := by ring
    rw [hsplit]
    have h1 : (((f.e : ℝ) + m + 2) + m) * ((N₀ : ℝ) / p ^ m) +
        ((m : ℝ) + 1) * (((p ^ m * totalDegreeNatDegree s l m - N₀ : ℕ) : ℝ) / p ^ m) ≤ ((f.e : ℝ) + 2 * m + 2) *
          ((((p ^ m * totalDegreeNatDegree s l m - N₀ : ℕ) : ℝ) / p ^ m) + (N₀ : ℝ) / p ^ m) := by
      nlinarith [mul_nonneg (by positivity : (0 : ℝ) ≤ (f.e : ℝ) + m + 1) hClosedBallMembership]
    rw [hX] at h1
    linarith
  unfold InfinitePlaceFinitePlaceCondition
  rw [hpowImpl, mul_assoc, evalEqNatDegree]
  have hsplit2 : c ^ (p ^ m * totalDegreeNatDegree s l m - N₀) * ev (PrimeFieldClosure p) (depInProof 2 (m + 1)) (x + e) P =
      c ^ (p ^ m * totalDegreeNatDegree s l m - N₀) * (ev (PrimeFieldClosure p) (depInProof 2 (m + 1)) (x + e) P - supportFilter p (PrimeFieldClosure p) m P x e) +
        grpOver p (truncateInProof (IhCases r) m) (PrimeFieldClosure p) (X (.inr (f, 0))) ^ f.mvPolynomialInProof_4 s l m *
          (c ^ (p ^ m * totalDegreeNatDegree s l m - N₀) * R) := by
    rw [← hQeq]
    ring
  rw [hsplit2]
  refine add_mem ?_ ?_
  · exact Submodule.mem_sup_right hPart_4
  · refine Submodule.mem_sup_left ?_
    have hspanImpl : grpOver p (truncateInProof (IhCases r) m) (PrimeFieldClosure p) (X (.inr (f, 0))) ^ f.mvPolynomialInProof_4 s l m ∈
        Submodule.span (PrimeFieldClosure p) {mvPolynomialSubfield p (m + 1) (X (.inr (f, 0)) ^ f.mvPolynomialInProof_4 s l m : MvPolynomial (IhCases r) ℤ)} := by
      rw [mvPolynomialEqGrpOver_3]
      exact Submodule.mem_span_singleton_self _
    have hmem := Submodule.mul_mem_mul hspanImpl (Submodule.mem_inf.2 ⟨hR1, hIsWeightedHomogeneousGtOne⟩)
    exact Submodule.mem_iSup_of_mem () (Submodule.mem_iSup_of_mem (Finset.mem_univ ()) hmem)

end Part

end PrimeSubfieldCondition_9

end Arithmetic.Flat.One
