import P.ArithmeticHyperbolicity.StalksLocalRings.FormsOn
import P.ArithmeticHyperbolicity.StalksLocalRings.DerivationIdentity
import P.ArithmeticHyperbolicity.StalksLocalRings.HrankRepr

noncomputable section

open MvPolynomial Arithmetic.V.SchemeSetting

namespace Arithmetic.Hyperbolic.Log.XNePrimeSpectrumTheory

variable {k K : Type} [Field k] [Field K] [Algebra k K] {n s d : ℕ} {Y₀ Y : Model k K}
  {g : Fin s → MvPolynomial (Fin (Y₀.M + 1)) k} {b₀ : Fin (Y.M + 1) → Fin (Y₀.M + 1)}

theorem valueNeZero_420 {A : Subalgebra k K} {q : PrimeSpectrum A} {t : A}
    (ht : t ∉ q.asIdeal) : (t : K) ≠ 0 :=
  fun h => ht (by
    rw [show t = 0 from Subtype.ext h]
    exact q.asIdeal.zero_mem)

theorem submoduleChartEqSubmodule (D : ModelMvPolynomialDualIsHomogeneous Y₀ Y g d b₀) :
    submoduleChart_4 Y₀ Y g d b₀ 0 = Submodule.span (Y.chartImpl 0) (Set.range D.ν) := by
  rw [D.hSubmoduleChartIdentity_2 0]
  simp [Y.x_zero]

theorem formsOnEqSubmodule (D : ModelMvPolynomialDualIsHomogeneous Y₀ Y g d b₀) :
    formsOnImpl Y₀ Y g d b₀ 0 = Submodule.span (Y.chartImpl 0) (Set.range D.ω) := by
  rw [D.hFormsOnIdentity 0]
  simp [Y.x_zero]

theorem chartMemSubmoduleChart [CharZero k] (hS : UltrafilterTendstoTendstoCharZero Y₀ Y g d n b₀) :
    ∃ (q : PrimeSpectrum (Y.chartImpl 0)) (v : Module.Basis (Fin (n + 1)) K (DerivationCarrier k K)),
      (∀ m, ∃ t : Y.chartImpl 0, t ∉ q.asIdeal ∧ (t : K) • v m ∈ submoduleChart_4 Y₀ Y g d b₀ 0) ∧
      ∀ w ∈ submoduleChart_4 Y₀ Y g d b₀ 0, ∀ m, v.repr w m ∈ Y.localRingImpl 0 q := by
  obtain ⟨M, hM⟩ := Ideal.exists_maximal (Y.chartImpl 0)
  obtain ⟨z, a, l, hloc⟩ := hS.powerSeriesEqMvPolynomial 0 ⟨M, hM.isPrime⟩ hM
  obtain ⟨-, v, -, -, -, -, hgen, hreg⟩ :=
    derivationIdentity_29 hS.trdeg hloc
  exact ⟨_, v, hgen, hreg⟩

theorem sumIdentity_348 [CharZero k] (hS : UltrafilterTendstoTendstoCharZero Y₀ Y g d n b₀)
    (D : ModelMvPolynomialDualIsHomogeneous Y₀ Y g d b₀) (E : Derivation k K K) :
    ∃ c : Fin D.R → K, ∑ i, c i • D.ν i = (E, 0) := by
  obtain ⟨q, v, hgen, -⟩ := chartMemSubmoduleChart hS
  have htop : Submodule.span K (Set.range D.ν) = ⊤ := by
    rw [eq_top_iff, ← v.span_eq, Submodule.span_le]
    rintro _ ⟨m, rfl⟩
    obtain ⟨t, ht, htv⟩ := hgen m
    rw [submoduleChartEqSubmodule D] at htv
    have h1 : (t : K) • v m ∈ Submodule.span K (Set.range D.ν) :=
      Submodule.span_le_restrictScalars (Y.chartImpl 0) K _ htv
    have h2 := Submodule.smul_mem _ (t : K)⁻¹ h1
    rwa [smul_smul, inv_mul_cancel₀ (valueNeZero_420 ht), one_smul] at h2
  have hE : ((E, 0) : DerivationCarrier k K) ∈ Submodule.span K (Set.range D.ν) := htop ▸ Submodule.mem_top
  exact (Submodule.mem_span_range_iff_exists_fun K).1 hE

theorem wEqZero_20 [CharZero k] (hS : UltrafilterTendstoTendstoCharZero Y₀ Y g d n b₀) (D : ModelMvPolynomialDualIsHomogeneous Y₀ Y g d b₀)
    (w : DerivationCarrier k K) (hw : ∀ a, D.ω a w = 0) : w = 0 := by
  classical
  obtain ⟨q, v, -, hreg⟩ := chartMemSubmoduleChart hS
  have hden : ∀ i m, ∃ s : Y.chartImpl 0, s ∉ q.asIdeal ∧ (s : K) * v.repr (D.ν i) m ∈ Y.chartImpl 0 :=
    fun i m => hreg _ (by rw [submoduleChartEqSubmodule D]; exact Submodule.subset_span ⟨i, rfl⟩) m
  choose σ hσ hPowEqOne_2 using hden
  have hkerImpl : Submodule.span K (Set.range D.ω) ≤
      LinearMap.ker (Module.Dual.eval K (DerivationCarrier k K) w) := by
    rw [Submodule.span_le]
    rintro _ ⟨a, rfl⟩
    simp [hw a]
  refine v.ext_elem_iff.2 fun m => ?_
  let S : Y.chartImpl 0 := ∏ i, σ i m
  have hSqImpl : S ∉ q.asIdeal := by
    intro h
    obtain ⟨i, -, hi⟩ := (Ideal.IsPrime.prod_mem_iff (hp := q.isPrime)).1 h
    exact hσ i m hi
  have hSK : (S : K) = ∏ i, (σ i m : K) := map_prod (Y.chartImpl 0).val _ _
  have hφ : (S : K) • v.coord m ∈ formsOnImpl Y₀ Y g d b₀ 0 := by
    change ∀ w' ∈ submoduleChart_4 Y₀ Y g d b₀ 0, ((S : K) • v.coord m) w' ∈ Y.chartImpl 0
    intro w' hw'
    rw [submoduleChartEqSubmodule D] at hw'
    obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun (Y.chartImpl 0)).1 hw'
    simp only [Subalgebra.smul_def, map_sum, map_smul, LinearMap.smul_apply,
      Module.Basis.coord_apply, smul_eq_mul]
    refine sum_mem fun i _ => ?_
    have hsplit : (S : K) = (σ i m : K) * ∏ i' ∈ Finset.univ.erase i, (σ i' m : K) := by
      rw [hSK]
      exact (Finset.mul_prod_erase _ (fun i' => (σ i' m : K)) (Finset.mem_univ i)).symm
    have : (c i : K) * ((S : K) * v.repr (D.ν i) m) =
        (c i : K) * (∏ i' ∈ Finset.univ.erase i, (σ i' m : K)) *
          ((σ i m : K) * v.repr (D.ν i) m) := by
      rw [hsplit]
      ring
    rw [this]
    exact mul_mem (mul_mem (c i).2 (prod_mem fun i' _ => (σ i' m).2)) (hPowEqOne_2 i m)
  have hOneIdentity_17 : (S : K) • v.coord m ∈ Submodule.span K (Set.range D.ω) :=
    Submodule.span_le_restrictScalars (Y.chartImpl 0) K _ (by rw [← formsOnEqSubmodule D]; exact hφ)
  have h0 := hkerImpl hOneIdentity_17
  rw [LinearMap.mem_ker, Module.Dual.eval_apply, LinearMap.smul_apply, Module.Basis.coord_apply,
    smul_eq_mul] at h0
  simpa using (mul_eq_zero.1 h0).resolve_left (valueNeZero_420 hSqImpl)

theorem linearMapNeZero_4 [CharZero k] (hS : UltrafilterTendstoTendstoCharZero Y₀ Y g d n b₀) (D : ModelMvPolynomialDualIsHomogeneous Y₀ Y g d b₀)
    (E : Fin n → Derivation k K K) (hE : LinearIndependent K E) :
    ∃ α, adjugateEqPerm (consInProof_3 (fun a => (D.ω a).comp (LinearMap.inl K _ _)) (fun a => D.ω a (0, 1)) E)
      α ≠ 0 := by
  let L : DerivationCarrier k K →ₗ[K] (Fin D.P → K) := LinearMap.pi fun a => D.ω a
  have hL : LinearMap.ker L = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    intro w hw
    exact wEqZero_20 hS D w fun a => congrFun hw a
  have hrows : LinearIndependent K (consInProof_15 E) := by
    have hfunImpl :
        (fun j => ((E j, 0) : DerivationCarrier k K)) = LinearMap.inl K (Derivation k K K) K ∘ E := by
      funext j
      simp
    unfold consInProof_15
    rw [linearIndependent_finCons]
    refine ⟨hfunImpl ▸ hE.map' (LinearMap.inl K (Derivation k K K) K) Submodule.ker_inl, ?_⟩
    intro h
    have hle : Submodule.span K (Set.range fun j => ((E j, 0) : DerivationCarrier k K)) ≤
        LinearMap.range (LinearMap.inl K (Derivation k K K) K) := by
      rw [Submodule.span_le]
      rintro _ ⟨j, rfl⟩
      exact ⟨E j, rfl⟩
    obtain ⟨y, hy⟩ := hle h
    simpa using congrArg Prod.snd hy
  have hB : consInProof_3 (fun a => (D.ω a).comp (LinearMap.inl K _ _)) (fun a => D.ω a (0, 1)) E =
      L ∘ consInProof_15 E := by
    funext i a
    refine Fin.cases ?_ (fun j => ?_) i <;> simp [consInProof_3, consInProof_15, L]
  rw [hB]
  exact valueNeZero_317 _ (hrows.map' L hL)

theorem valuationEqOne_197 {b₁ : Fin (Y₀.M + 1)} {b : Fin (Y.M + 1)}
    {q : PrimeSpectrum (Y.chartImpl b)} {z : Fin n → K} {a : Fin n → ℕ} {l : Fin s}
    {O : ValuationSubring K} (hb : Y₀.chartImpl b₁ ≤ Y.chartImpl b)
    (hch : ∀ w ∈ Y.chartImpl b, w ∈ O) (hWMemO : ∀ w ∈ Y.localRingImpl b q, w ∈ O)
    (hloc : LocalRingUnivCondition Y₀ Y g d b₁ b q z a l) (hoff : OffBoundary g d Y₀.x O) (m : Fin n)
    (hm : 0 < a m) : O.valuation (z m) = 1 := by
  have hY0Impl : ∀ i, Y₀.x i / Y₀.x b₁ ∈ O := fun i => hch _ (hb (chartMembership Y₀ b₁ i))
  obtain ⟨l', hl'⟩ := hoff b₁ (Y₀.x_ne b₁) hY0Impl
  have hz : ∀ i, z i ∈ O := fun i => hWMemO _ (hloc.1 i).1
  have hValueNeZero : ∏ i, z i ^ a i ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun i _ => pow_ne_zero _ (hloc.1 i).2.1
  have hquot : aeval Y₀.x (g l') / Y₀.x b₁ ^ d / ∏ i, z i ^ a i ∈ O := hWMemO _ (hloc.2.2.2.2 l')
  have hsplit : ∏ i, z i ^ a i =
      z m * (z m ^ (a m - 1) * ∏ i ∈ Finset.univ.erase m, z i ^ a i) := by
    rw [← mul_assoc, ← pow_succ', Nat.sub_add_cancel hm]
    exact (Finset.mul_prod_erase _ (fun i => z i ^ a i) (Finset.mem_univ m)).symm
  have hrestImpl : z m ^ (a m - 1) * ∏ i ∈ Finset.univ.erase m, z i ^ a i ∈ O :=
    mul_mem (pow_mem (hz m) _) (prod_mem fun i _ => pow_mem (hz i) _)
  have h1 : O.valuation (∏ i, z i ^ a i) ≤ O.valuation (z m) := by
    rw [hsplit, map_mul]
    exact mul_le_of_le_one_right' ((O.valuation_le_one_iff _).2 hrestImpl)
  have h2 : O.valuation (aeval Y₀.x (g l') / Y₀.x b₁ ^ d) ≤ O.valuation (∏ i, z i ^ a i) := by
    rw [← div_mul_cancel₀ (aeval Y₀.x (g l') / Y₀.x b₁ ^ d) hValueNeZero, map_mul]
    exact mul_le_of_le_one_left' ((O.valuation_le_one_iff _).2 hquot)
  exact le_antisymm ((O.valuation_le_one_iff _).2 (hz m)) (hl'.trans (h2.trans h1))

theorem powMemO_12 (D : ModelMvPolynomialDualIsHomogeneous Y₀ Y g d b₀) {b : Fin (Y.M + 1)} {O : ValuationSubring K}
    (hch : ∀ w ∈ Y.chartImpl b, w ∈ O) {w : DerivationCarrier k K} {t : Y.chartImpl b}
    (ht : O.valuation (t : K) = 1) (htwImpl : (t : K) • w ∈ submoduleChart_4 Y₀ Y g d b₀ b) (a' : Fin D.P) :
    ((Y.x b ^ (D.kf + 1))⁻¹ • D.ω a') w ∈ O := by
  have hω : (Y.x b ^ (D.kf + 1))⁻¹ • D.ω a' ∈ formsOnImpl Y₀ Y g d b₀ b := by
    rw [D.hFormsOnIdentity b]
    exact Submodule.subset_span ⟨a', rfl⟩
  have h1 : ((Y.x b ^ (D.kf + 1))⁻¹ • D.ω a') ((t : K) • w) ∈ Y.chartImpl b :=
    (show ∀ w' ∈ submoduleChart_4 Y₀ Y g d b₀ b, ((Y.x b ^ (D.kf + 1))⁻¹ • D.ω a') w' ∈ Y.chartImpl b from hω)
      _ htwImpl
  rw [map_smul, smul_eq_mul] at h1
  have ht0Impl : (t : K) ≠ 0 := by
    intro h
    rw [h, map_zero] at ht
    exact zero_ne_one ht
  have hti : (t : K)⁻¹ ∈ O := by rw [← O.valuation_le_one_iff, map_inv₀, ht, inv_one]
  rw [← inv_mul_cancel_left₀ ht0Impl (((Y.x b ^ (D.kf + 1))⁻¹ • D.ω a') w)]
  exact mul_mem hti (hch _ h1)

theorem addGtLinearMap [CharZero k] (hS : UltrafilterTendstoTendstoCharZero Y₀ Y g d n b₀) (D : ModelMvPolynomialDualIsHomogeneous Y₀ Y g d b₀) :
    DerivationLinearIndependentCondition_2 Y₀ Y g d n ((n + 1) * (D.kf + 1)) (fun a => (D.ω a).comp (LinearMap.inl K _ _))
      (fun a => D.ω a (0, 1)) := by
  classical
  refine ⟨fun E hE => linearMapNeZero_4 hS D E hE, ?_⟩
  intro O hO b hb
  have hch : ∀ w ∈ Y.chartImpl b, w ∈ O := fun w hw => wMemO hO hb hw
  obtain ⟨q, hMStrictBound, hq⟩ := valuationEqOne_81 hch
  have hWMemO : ∀ w ∈ Y.localRingImpl b q, w ∈ O := fun w hw => wMemO_2 hch hq hw
  obtain ⟨z, a, l, hloc⟩ := hS.powerSeriesEqMvPolynomial b q hMStrictBound
  obtain ⟨F, v, -, -, hvImpl, hrepr, hgen, -⟩ :=
    derivationIdentity_29 hS.trdeg hloc
  have hu0 : ∀ m, ∃ u : K, (u = z m ∨ u = z m + 1) ∧ u ≠ 0 ∧ u ∈ Y.localRingImpl b q ∧
      u⁻¹ ∈ Y.localRingImpl b q := fun m => addNeLocalRing (hloc.1 m).1
  choose u hu using hu0
  refine ⟨fun m => if 0 < a m then z m else u m, fun i => ?_, fun α => ?_⟩
  · by_cases hi : 0 < a i
    · simp only [hi, ite_true]
      exact ⟨(hloc.1 i).2.1, fun hoff =>
        valuationEqOne_197 (hS.boxIdentity_2 b) hch hWMemO hloc hoff i hi⟩
    · simp only [hi, ite_false]
      exact ⟨(hu i).2.1, fun _ =>
        valuationEqOne_79 (hWMemO _ (hu i).2.2.1) (hWMemO _ (hu i).2.2.2) (hu i).2.1⟩
  · let W : Matrix (Fin (n + 1)) (Fin (n + 1)) K :=
      Matrix.of fun m c => ((Y.x b ^ (D.kf + 1))⁻¹ • D.ω (α c)) (v m)
    have hWO : W.det ∈ O := by
      have hmem : ∀ m c, W m c ∈ O := by
        intro m c
        obtain ⟨t, ht, htv⟩ := hgen m
        exact powMemO_12 D hch (hq t ht) htv (α c)
      let W' : Matrix (Fin (n + 1)) (Fin (n + 1)) O := Matrix.of fun m c => ⟨W m c, hmem m c⟩
      have hdetImpl : W.det = O.subtype W'.det := by
        rw [RingHom.map_det]
        rfl
      rw [hdetImpl]
      exact (W'.det).2
    refine ⟨(∏ m, if 0 < a m then 1 else u m) * W.det, mul_mem (prod_mem fun m _ => ?_) hWO,
      fun E => ?_⟩
    · split_ifs
      · exact one_mem O
      · exact hWMemO _ (hu m).2.2.1
    · have h0 : v 0 = (0, 1) := by
        rw [hvImpl]
        rfl
      rw [linearMapEqMatrix v D.ω E α, matrixIdentity_561 v h0 E]
      have mulLeAdd : (Matrix.of fun j m => v.repr (E j, 0) m.succ) =
          Matrix.of fun j m => E j (z m) / smoothTransitionLog z a m := by
        ext j m
        simp [(hrepr (E j) 0).2 m]
      rw [mulLeAdd, matrixEqMatrixDependent E z (smoothTransitionLog z a) (fun m => if 0 < a m then z m else u m)
        (fun m => if 0 < a m then 1 else u m) ?_]
      · have hW : (Matrix.of fun m c => D.ω (α c) (v m)) = (Y.x b ^ (D.kf + 1)) • W := by
          ext m c
          simp [W, mul_inv_cancel_left₀ (pow_ne_zero _ (Y.x_ne b))]
        rw [hW, Matrix.det_smul, Fintype.card_fin, ← pow_mul, mul_comm (D.kf + 1)]
        ring
      · intro j m
        by_cases hm : 0 < a m
        · simp [smoothTransitionLog, hm]
        · have hum := (hu m).2.1
          have hE : E j (u m) = E j (z m) := by
            rcases (hu m).1 with h | h <;> simp [h]
          simp only [smoothTransitionLog, hm, ite_false, div_one]
          rw [div_mul_cancel₀ _ hum, hE]

end Arithmetic.Hyperbolic.Log.XNePrimeSpectrumTheory
