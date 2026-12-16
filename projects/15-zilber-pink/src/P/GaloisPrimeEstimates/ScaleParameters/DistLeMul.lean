module
public import P.GaloisPrimeEstimates.ScaleParameters.TowerConstants
public import P.GaloisPrimeEstimates.ScaleParameters.DistHS
public import P.Framework.PointHyperplaneModels.EmbeddingsAndLimits.Setoid
public import P.GaloisPrimeEstimates.ScaleParameters.LtOfLtOfLePowPosLe
public import P.GaloisPrimeEstimates.ScaleParameters.ResDistSmul
public import P.GaloisPrimeEstimates.ScaleParameters.IsRatLeSuppLog

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ZeroFreeHalfPlane
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry ArithmeticProofFramework.RadialMetricAction

variable (w : PairMemDomUpperData) {sc : UltrafilterTendstoAtTopRepData}

theorem equivProdProdProdComm {q qc v' : ℕ} [NeZero q] [NeZero qc] (hq : q = qc * v') {L : MixedSampleSpace → ZMod q} (hL : IsUniformLocal L)
    {c : MixedSampleSpace → ZMod qc} (hc : ∀ ω, (c ω).val = (L ω).val % qc) {Rx : MixedSampleSpace → Fin v'}
    (castAddInProof_7 : ∀ ω, (Rx ω : ℕ) = (L ω).val / qc) : IsUniformLocal (fun ω => (c ω, Rx ω)) := by
  classical
  subst hq
  have hvImpl : ∀ x : ZMod (qc * v'), x.val / qc < v' := fun x => Nat.div_lt_of_lt_mul (ZMod.val_lt x)
  let f : ZMod (qc * v') → ZMod qc × Fin v' := fun x => ((x.val : ZMod qc), ⟨x.val / qc, hvImpl x⟩)
  have hf : Function.Injective f := by
    intro x y hxy
    simp only [f, Prod.mk.injEq, Fin.mk.injEq] at hxy
    obtain ⟨h1, h2⟩ := hxy
    have h1Impl : x.val % qc = y.val % qc := by
      have := congrArg ZMod.val h1
      rwa [ZMod.val_natCast, ZMod.val_natCast] at this
    apply ZMod.val_injective
    calc x.val = qc * (x.val / qc) + x.val % qc := (Nat.div_add_mod _ _).symm
      _ = qc * (y.val / qc) + y.val % qc := by rw [h1Impl, h2]
      _ = y.val := Nat.div_add_mod _ _
  have hcard : Fintype.card (ZMod (qc * v')) = Fintype.card (ZMod qc × Fin v') := by
    rw [Fintype.card_prod, ZMod.card, ZMod.card, Fintype.card_fin]
  have heq : (fun ω => (c ω, Rx ω)) =
      fun ω => Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).2 ⟨hf, hcard⟩) (L ω) := by
    funext ω
    rw [Equiv.ofBijective_apply]
    refine Prod.ext (ZMod.val_injective qc ?_) (Fin.ext ?_)
    · show (c ω).val = ((L ω).val : ZMod qc).val
      rw [hc ω, ZMod.val_natCast]
    · exact castAddInProof_7 ω
  rw [heq]
  exact ExportDependsOnTheory.submoduleIndep hL _

theorem zModGt_57 {q qc Ω u v' : ℕ} [NeZero q] [NeZero qc] (hq : q = qc * v') (hqc : qc = Ω * u)
    {L : MixedSampleSpace → ZMod q} (hL : IsUniformLocal L) {c : MixedSampleSpace → ZMod qc} (hc : ∀ ω, (c ω).val = (L ω).val % qc)
    {V : MixedSampleSpace → Fin (u * v')} (hV : ∀ ω, (V ω : ℕ) = (L ω).val / Ω) (m : ℕ) [NeZero m] (hm : m ≤ Ω) :
    ∃ E : MixedSampleSpace → ZMod m, IsUniformLocal E ∧ Indep E V ∧
      ZModCondition_2 ((m : ℝ) / Ω) (fun ω => E ω + ((Ω * (V ω : ℕ) : ℕ) : ZMod m)) (lieLeNorm L) ∧
      ZModCondition_2 ((m : ℝ) / Ω) (fun ω => E ω + ((Ω * ((V ω : ℕ) % u) : ℕ) : ZMod m)) (lieLeNorm c) := by
  haveI : NeZero Ω := ⟨fun h => NeZero.ne qc (by rw [hqc, h, zero_mul])⟩
  have hq' : q = Ω * (u * v') := by rw [hq, hqc, mul_assoc]
  set X₀ : MixedSampleSpace → ZMod Ω := fun ω => ((L ω).val : ZMod Ω) with hValuationIdentity_3
  have hZModIdentity_42 : ∀ ω, (X₀ ω).val = (L ω).val % Ω := fun ω => by simp only [hValuationIdentity_3, ZMod.val_natCast]
  obtain ⟨hIndepIff_11, -, hind⟩ := indepIff.mp (equivProdProdProdComm hq' hL (c := X₀) hZModIdentity_42 (Rx := V) hV)
  obtain ⟨E, Q, hGt_9, hDivDivEqMulDiv_3, hpr⟩ := fEqCoeff (q := Ω) (m := m) hm hIndepIff_11 hind
  have squarefreeInProof_10 : IsUniformLocal E := (indepIff.mp hGt_9).1
  have hEi : Indep E V := hDivDivEqMulDiv_3.mono (fun ω ω' h => (Prod.mk.inj h).1) (fun _ _ h => h)
  have key : ∀ ω, lieLeNorm X₀ ω = lieLeNorm E ω + m * (Q ω : ℕ) → E ω = (((L ω).val % Ω : ℕ) : ZMod m) := by
    intro ω h
    have h' : (((L ω).val % Ω : ℕ) : ℤ) = ((E ω).val : ℤ) + m * (Q ω : ℕ) := by
      rw [← hZModIdentity_42 ω]
      exact h
    have h'' := congrArg (fun z : ℤ => (z : ZMod m)) h'
    simp only [Int.cast_natCast, Int.cast_add, Int.cast_mul, ZMod.natCast_self, zero_mul, add_zero,
      ZMod.natCast_zmod_val] at h''
    exact h''.symm
  refine ⟨E, squarefreeInProof_10, hEi, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · exact (Indep.mvPolynomialDvdAeval squarefreeInProof_10 hEi fun v => Equiv.addRight (((Ω * (v : ℕ) : ℕ) : ZMod m))).1
  · refine le_trans (unfoldMeasureRealMonoLe (B := fun ω => lieLeNorm X₀ ω ≠ lieLeNorm E ω + m * (Q ω : ℕ)) fun ω hNeInProof heq => hNeInProof ?_) hpr
    simp only [submoduleInProof_2, lieLeNorm, Int.cast_natCast]
    rw [key ω heq, ← Nat.cast_add, hV ω, Nat.mod_add_div]
  · exact (Indep.mvPolynomialDvdAeval squarefreeInProof_10 hEi fun v => Equiv.addRight (((Ω * ((v : ℕ) % u) : ℕ) : ZMod m))).1
  · refine le_trans (unfoldMeasureRealMonoLe (B := fun ω => lieLeNorm X₀ ω ≠ lieLeNorm E ω + m * (Q ω : ℕ)) fun ω hNeInProof heq => hNeInProof ?_) hpr
    simp only [submoduleInProof_2, lieLeNorm, Int.cast_natCast]
    rw [key ω heq, hc ω, hqc, Nat.mod_mul, Nat.cast_add, hV ω]

theorem PairMemDomUpperData.AtTopMeasureCondition.distLeMul_30 {q qc Ω u v' : ℕ} [NeZero q] [NeZero qc] (hq : q = qc * v') (hqc : qc = Ω * u)
    (hn : sc.n = 1) {a : ℕ → ℝ → ℝ≥0} (J : w.AtTopMeasureCondition sc q a) (MatrixSuccCondition : w.AtTopMeasureCondition sc qc a) {L : MixedSampleSpace → ZMod q} (hL : IsUniformLocal L)
    {c : MixedSampleSpace → ZMod qc} (hc : ∀ ω, (c ω).val = (L ω).val % qc) (mvPowerSeriesPderiv : 10 * sc.Y ≤ sc.τ * Ω) {r : ℝ≥0} (hr : 1 ≤ r) :
    dist (MatrixSuccCondition.Y c ⊞₂ r • entropyFiltration w.A.toGaussianGeometry fun ω => (L ω).val / Ω)
      (J.Y L ⊞₂ r • entropyFiltration w.A.toGaussianGeometry fun ω => (L ω).val / Ω) ≤ 50 * sc.e := by
  classical
  have hTBound_2 := sc.tEqLeSelfPowLe
  have hIndepGt := sc.maxBound
  have he0 := sc.valuePos
  have hEBound := sc.addLeLog
  have inlInProof_57 := sc.valuePos_2
  have hAddEqLeTrans := sc.hPowBound_2
  have hΛ := sc.hPowBound
  have hT0Impl : 0 < sc.T := by linarith
  have hScEqBy_4 : sc.e * sc.T ≤ 1 := by rwa [le_div_iff₀ hT0Impl] at hEBound
  have he1 : sc.e ≤ 1 / 100 := by
    rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 100)]
    nlinarith
  have hG1Impl : 1 ≤ sc.G := by linarith
  have hτ1 : sc.τ ≤ 1 := by
    have h1 : sc.e / sc.T ≤ 1 := by rw [div_le_one hT0Impl]; linarith
    exact hAddEqLeTrans.trans (pow_le_one₀ (div_nonneg he0.le hT0Impl.le) h1)
  set X := sc.G / sc.e with hAlgebraMapEqEval
  have hIsLocalizationIdentity_3 : 1 / sc.e ≤ X := div_le_div_of_nonneg_right hG1Impl he0.le
  have hGX : sc.G ≤ X := by rw [hAlgebraMapEqEval, le_div_iff₀ he0]; nlinarith
  have hTe : sc.T ≤ 1 / sc.e := by rw [le_div_iff₀ he0]; linarith
  have hMulEqBy_76 : sc.T * sc.T ≤ X := by
    calc sc.T * sc.T ≤ sc.G * (1 / sc.e) := mul_le_mul hIndepGt hTe hT0Impl.le (by linarith)
      _ = X := by rw [hAlgebraMapEqEval]; ring
  have hMulLeMulLeftIdentity : 10 ^ 4 ≤ X := by nlinarith
  have hX1 : 1 ≤ X := by linarith
  have isometryInProof_8 : sc.T ≤ X := hIndepGt.trans hGX
  have hPowEqBy_215 : 10 * sc.T / sc.e ≤ 10 * X ^ 2 := by
    rw [div_eq_mul_one_div, mul_assoc]
    have : sc.T * (1 / sc.e) ≤ X * X := mul_le_mul isometryInProof_8 hIsLocalizationIdentity_3 (by positivity) (by linarith)
    calc 10 * (sc.T * (1 / sc.e)) ≤ 10 * (X * X) := by linarith
      _ = 10 * X ^ 2 := by ring
  have hX2 : 1 ≤ X ^ 2 := one_le_pow₀ hX1
  have ecInProof_2 : X ≤ X ^ 2 := by
    calc X = X * 1 := by ring
      _ ≤ X * X := by gcongr
      _ = X ^ 2 := by ring
  have hq' : q = Ω * (u * v') := by rw [hq, hqc, mul_assoc]
  haveI : NeZero Ω := ⟨fun h => NeZero.ne qc (by rw [hqc, h, zero_mul])⟩
  have hMulIdentity_161 : ∀ ω, (L ω).val / Ω < u * v' := fun ω =>
    Nat.div_lt_of_lt_mul (lt_of_lt_of_eq (ZMod.val_lt (L ω)) hq')
  set V : MixedSampleSpace → Fin (u * v') := fun ω => ⟨(L ω).val / Ω, hMulIdentity_161 ω⟩ with hVdef
  have hV : ∀ ω, (V ω : ℕ) = (L ω).val / Ω := fun ω => rfl
  have locInProof_65 : Loc V := by
    obtain ⟨I, hI⟩ := hL.1
    refine ⟨I, ?_⟩
    intro x y h
    exact Fin.ext (show (L x).val / Ω = (L y).val / Ω by rw [hI h])
  have hOneIdentity_15 : IsUniformLocal V := by
    have hZModIdentity_42 : ∀ ω, (((L ω).val : ZMod Ω)).val = (L ω).val % Ω := fun ω => ZMod.val_natCast _ _
    exact (indepIff.mp (equivProdProdProdComm hq' hL (c := fun ω => ((L ω).val : ZMod Ω)) hZModIdentity_42 (Rx := V) hV)).2.1
  have huv : 0 < u * v' := Nat.pos_of_ne_zero fun h => NeZero.ne q (by rw [hq', h, mul_zero])
  have hOneBound_33 : (1 : ℝ) ≤ Ω := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne Ω)
  have hHV : H V ≤ sc.T := by
    rw [IsUniformLocal.H hOneIdentity_15, Fintype.card_fin]
    calc Real.log ((u * v' : ℕ) : ℝ) ≤ Real.log q := by
          apply Real.log_le_log (by exact_mod_cast huv)
          rw [hq']
          push_cast
          exact le_mul_of_one_le_left (by positivity) hOneBound_33
      _ ≤ sc.T := J.hCardBound
  have hDepth : ∀ ω, (L ω).val / qc < v' := fun ω =>
    Nat.div_lt_of_lt_mul (lt_of_lt_of_eq (ZMod.val_lt (L ω)) hq)
  have hcu : IsUniformLocal c :=
    (indepIff.mp (equivProdProdProdComm hq hL hc (Rx := fun ω => ⟨(L ω).val / qc, hDepth ω⟩) fun _ => rfl)).1
  have hFV : entropyFiltration w.A.toGaussianGeometry (fun ω => (L ω).val / Ω) = entropyFiltration w.A.toGaussianGeometry V :=
    leAntisymmSetoidBoundEq (fun ω ω' h => by rw [← hV ω, ← hV ω', h]) (fun ω ω' h => Fin.ext h)
  rw [hFV]
  set F := entropyFiltration w.A.toGaussianGeometry V with hArgIdentity
  refine le_trans (antitoneGeDist F (MatrixSuccCondition.Y c) (J.Y L) hr) ?_
  show dist (MatrixSuccCondition.Y c ⊞₂ (1 : ℝ≥0) • F) (J.Y L ⊞₂ (1 : ℝ≥0) • F) ≤ 50 * sc.e
  rw [one_smul]
  have hN1 : 1 ≤ √sc.T := Real.one_le_sqrt.mpr (by linarith)
  have hF := algebraMapInProof_9 w locInProof_65 hN1 he0 (by linarith) (by rw [Real.sq_sqrt hT0Impl.le]; exact hHV)
  rw [Real.sq_sqrt hT0Impl.le] at hF
  have hF0 : F.firstMoment = 0 := (w.A.toGaussianGeometry.normIdentity (setoidKer locInProof_65)).1
  set δ := sc.e / 10 with hAddIdentity_8
  have hValueNonneg : 0 < δ := by positivity
  have hδ1 : δ ≤ 1 := by linarith
  have hR2Impl : (1 : ℝ) ≤ 10 * sc.T / sc.e := by rw [le_div_iff₀ he0]; linarith
  obtain ⟨A', hApprox, hHA_2⟩ := MatrixSuccCondition.approx c hcu
  obtain ⟨B', hRankEqHrank, hNatDegreeLeM⟩ := J.approx L hL
  obtain ⟨v₁, hv₁, hDivDivEqMulDiv_5, -⟩ := isRatLeSuppLog w hApprox hF0 hF hValueNonneg hδ1 hG1Impl hR2Impl rfl rfl
  obtain ⟨v₂, hv₂, hDivDivEqMulDiv_4, -⟩ := isRatLeSuppLog w hRankEqHrank hF0 hF hValueNonneg hδ1 hG1Impl hR2Impl rfl rfl
  have hx₁ : w.IsHomogeneousSubalgebraCondition (MatrixSuccCondition.Y c ⊞₂ F) (2 * (sc.G + 10 * sc.T / sc.e + 4))
      (sc.G + 2000 * (√sc.T + 1) + 2000 * (sc.G + 10 * sc.T / sc.e + 4) *
        Real.log (2 * (sc.G + 10 * sc.T / sc.e + 4) / δ)) (2 * sc.e + 8 * δ) := by
    refine ⟨v₁, hv₁, ?_⟩
    calc dist v₁ (MatrixSuccCondition.Y c ⊞₂ F) ≤ dist v₁ (A' ⊞₂ F) + dist (A' ⊞₂ F) (MatrixSuccCondition.Y c ⊞₂ F) := dist_triangle _ _ _
      _ ≤ (sc.e + 8 * δ) + (dist A' (MatrixSuccCondition.Y c) + dist F F) := add_le_add hDivDivEqMulDiv_5 (distBound _ _ _ _)
      _ ≤ 2 * sc.e + 8 * δ := by rw [dist_self]; linarith
  have hx₂ : w.IsHomogeneousSubalgebraCondition (J.Y L ⊞₂ F) (2 * (sc.G + 10 * sc.T / sc.e + 4))
      (sc.G + 2000 * (√sc.T + 1) + 2000 * (sc.G + 10 * sc.T / sc.e + 4) *
        Real.log (2 * (sc.G + 10 * sc.T / sc.e + 4) / δ)) (2 * sc.e + 8 * δ) := by
    refine ⟨v₂, hv₂, ?_⟩
    calc dist v₂ (J.Y L ⊞₂ F) ≤ dist v₂ (B' ⊞₂ F) + dist (B' ⊞₂ F) (J.Y L ⊞₂ F) := dist_triangle _ _ _
      _ ≤ (sc.e + 8 * δ) + (dist B' (J.Y L) + dist F F) := add_le_add hDivDivEqMulDiv_4 (distBound _ _ _ _)
      _ ≤ 2 * sc.e + 8 * δ := by rw [dist_self]; linarith
  set S := 20 * X ^ 2 with hSdef
  have hS0 : 0 < S := by positivity
  set K := sc.e ^ 2 / (800 * S) with hLogIdentity_4
  have hK0 : 0 < K := by positivity
  have hSK : √(8 * S * K) = sc.e / 10 := by
    rw [hLogIdentity_4, show 8 * S * (sc.e ^ 2 / (800 * S)) = (sc.e / 10) ^ 2 by field_simp; ring]
    exact Real.sqrt_sq (by positivity)
  have hSA : sc.G + 2 * δ ≤ S := by linarith
  have modMonomialInProof : 10 * sc.T / sc.e + 2 * δ ≤ S := by linarith
  have M1Impl : sc.ω.EvalGtNcardCondition sc.e _ := MatrixSuccCondition.names c hcu
  have M2 : sc.ω.EvalGtNcardCondition sc.e _ := J.names L hL
  have M3Impl := w.addGtDist (MatrixSuccCondition.approx c hcu) hF hValueNonneg hSA modMonomialInProof hK0 sc.ω
  have NumberFieldValuationCondition := w.addGtDist (J.approx L hL) hF hValueNonneg hSA modMonomialInProof hK0 sc.ω
  have hfin := TotalDegreeRegularCondition.EvalGtNcardCondition.depGt sc.ω (TotalDegreeRegularCondition.EvalGtNcardCondition.depGt sc.ω (TotalDegreeRegularCondition.EvalGtNcardCondition.depGt sc.ω M1Impl M2) M3Impl) NumberFieldValuationCondition
  replace hfin : sc.ω.EvalGtNcardCondition (sc.e + sc.e + (sc.G + 2000 * (√sc.T + 1) + 2000 * S * (2 * S / δ)) / (K * sc.ω.Λ) +
      (sc.G + 2000 * (√sc.T + 1) + 2000 * S * (2 * S / δ)) / (K * sc.ω.Λ)) fun P => dist (w.A.reduceFiltration P (MatrixSuccCondition.Y c ⊞₂ F)) (w.A.reduceFiltration P (J.Y L ⊞₂ F)) ≤
      10 * sc.e + 16 * δ + 2 * (sc.e / 10) := by
    refine hfin.mono sc.ω le_rfl fun P errInProof_14 hP => ?_
    obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := hP
    have hPY := (sc.existsComputableEffectiveCase P errInProof_14).2
    haveI : NeZero ((P : ℕ) ^ sc.n) := ⟨pow_ne_zero _ P.2.ne_zero⟩
    have hMStrictBound_2 : (((P : ℕ) ^ sc.n : ℕ) : ℝ) = P := by rw [hn, pow_one]
    have hValuePos_34 : (0 : ℝ) < Ω := by linarith
    have realInProof_106 : (((P : ℕ) ^ sc.n : ℕ) : ℝ) / Ω ≤ sc.τ := by
      rw [div_le_iff₀ hValuePos_34, hMStrictBound_2]
      have : (0 : ℝ) ≤ P := by positivity
      linarith
    have hIsUnitEqBy_5 : (P : ℕ) ^ sc.n ≤ Ω := by
      have : (((P : ℕ) ^ sc.n : ℕ) : ℝ) ≤ Ω := by
        rw [hMStrictBound_2]
        have : (0 : ℝ) ≤ P := by positivity
        have : sc.τ * Ω ≤ Ω := mul_le_of_le_one_left hValuePos_34.le hτ1
        linarith
      exact_mod_cast this
    obtain ⟨E, squarefreeInProof_10, hEi, hLogEqMulNonneg_2, hContDiffOnIdentity⟩ := zModGt_57 hq hqc hL hc hV ((P : ℕ) ^ sc.n) hIsUnitEqBy_5
    have d1 := h1 _ ⟨hContDiffOnIdentity.1, hContDiffOnIdentity.2.trans realInProof_106⟩
    have d2 := h2 _ ⟨hLogEqMulNonneg_2.1, hLogEqMulNonneg_2.2.trans realInProof_106⟩
    have hResIdentity_12 : w.A.reduceFiltration P F = entropyFiltration (w.A.res P) V := resIdentity_4 P locInProof_65
    have hValuationIff := (w.coneIdentity_20 MatrixSuccCondition.of_applyInProof MatrixSuccCondition.le_one P locInProof_65 squarefreeInProof_10 hEi
        fun v => ((Ω * ((v : ℕ) % u) : ℕ) : ZMod ((P : ℕ) ^ sc.n))).trans
      (w.coneIdentity_20 J.of_applyInProof J.le_one P locInProof_65 squarefreeInProof_10 hEi
        fun v => ((Ω * (v : ℕ) : ℕ) : ZMod ((P : ℕ) ^ sc.n))).symm
    have t1 := (distBound (w.A.reduceFiltration P (MatrixSuccCondition.Y c)) (entropyFiltration (w.A.res P) V)
      (w.coneImpl P sc.n a fun ω => E ω + ((Ω * ((V ω : ℕ) % u) : ℕ) : ZMod ((P : ℕ) ^ sc.n)))
      (entropyFiltration (w.A.res P) V))
    have t3Impl := (distBound (w.coneImpl P sc.n a fun ω => E ω + ((Ω * (V ω : ℕ) : ℕ) : ZMod ((P : ℕ) ^ sc.n)))
      (entropyFiltration (w.A.res P) V) (w.A.reduceFiltration P (J.Y L)) (entropyFiltration (w.A.res P) V))
    rw [dist_self] at t1 t3Impl
    rw [dist_comm] at d2
    have tr := dist_triangle4 (w.A.reduceFiltration P (MatrixSuccCondition.Y c) ⊞₂ entropyFiltration (w.A.res P) V)
      ((w.coneImpl P sc.n a fun ω => E ω + ((Ω * ((V ω : ℕ) % u) : ℕ) : ZMod ((P : ℕ) ^ sc.n))) ⊞₂ entropyFiltration (w.A.res P) V)
      ((w.coneImpl P sc.n a fun ω => E ω + ((Ω * (V ω : ℕ) : ℕ) : ZMod ((P : ℕ) ^ sc.n))) ⊞₂ entropyFiltration (w.A.res P) V)
      (w.A.reduceFiltration P (J.Y L) ⊞₂ entropyFiltration (w.A.res P) V)
    have t2 : dist ((w.coneImpl P sc.n a fun ω => E ω + ((Ω * ((V ω : ℕ) % u) : ℕ) : ZMod ((P : ℕ) ^ sc.n))) ⊞₂
        entropyFiltration (w.A.res P) V) ((w.coneImpl P sc.n a fun ω => E ω + ((Ω * (V ω : ℕ) : ℕ) : ZMod ((P : ℕ) ^ sc.n))) ⊞₂
        entropyFiltration (w.A.res P) V) = 0 := by rw [hValuationIff, dist_self]
    have hmid : dist (w.A.reduceFiltration P (MatrixSuccCondition.Y c) ⊞₂ w.A.reduceFiltration P F) (w.A.reduceFiltration P (J.Y L) ⊞₂ w.A.reduceFiltration P F) ≤
        2 * sc.e := by
      rw [hResIdentity_12]
      linarith
    rw [hSK] at h3 h4
    rw [dist_comm] at h4
    have := dist_triangle4 (w.A.reduceFiltration P (MatrixSuccCondition.Y c ⊞₂ F)) (w.A.reduceFiltration P (MatrixSuccCondition.Y c) ⊞₂ w.A.reduceFiltration P F)
      (w.A.reduceFiltration P (J.Y L) ⊞₂ w.A.reduceFiltration P F) (w.A.reduceFiltration P (J.Y L ⊞₂ F))
    linarith
  have hsq : √sc.T ≤ sc.T := by
    calc √sc.T = √sc.T * 1 := by ring
      _ ≤ √sc.T * √sc.T := by gcongr
      _ = sc.T := Real.mul_self_sqrt hT0Impl.le
  have hNNRealEqBy : √sc.T + 1 ≤ 2 * X := by linarith
  have h5 : X ≤ X ^ 5 := le_self_pow₀ hX1 (by norm_num)
  have hPowEqBy_292 : 1 / sc.e ^ 2 ≤ X ^ 2 := by
    rw [one_div, ← inv_pow, ← one_div]
    exact pow_le_pow_left₀ (by positivity) hIsLocalizationIdentity_3 2
  have hMulEqFieldSimp : 2 * S / δ ≤ 400 * X ^ 3 := by
    rw [hAddIdentity_8, div_div_eq_mul_div, show 2 * S * 10 / sc.e = 20 * S * (1 / sc.e) by ring]
    calc 20 * S * (1 / sc.e) ≤ 20 * S * X := by gcongr
      _ = 400 * X ^ 3 := by rw [hSdef]; ring
  have ha3Impl : sc.G + 2000 * (√sc.T + 1) + 2000 * S * (2 * S / δ) ≤ 2 * 10 ^ 7 * X ^ 5 := by
    have : 2000 * S * (2 * S / δ) ≤ 16 * 10 ^ 6 * X ^ 5 := by
      calc 2000 * S * (2 * S / δ) ≤ 2000 * (20 * X ^ 2) * (400 * X ^ 3) := by rw [hSdef]; gcongr
        _ = 16 * 10 ^ 6 * X ^ 5 := by ring
    linarith
  have hPowEqMinLeRight : (sc.G + 2000 * (√sc.T + 1) + 2000 * S * (2 * S / δ)) / (K * sc.ω.Λ) ≤ 1 / 10 := by
    rw [← div_div]
    refine ltOfLtOfLePowPosLe hMulLeMulLeftIdentity ?_ hΛ
    rw [hLogIdentity_4, div_div_eq_mul_div]
    calc _ ≤ 2 * 10 ^ 7 * X ^ 5 * (800 * S) / sc.e ^ 2 := by gcongr
      _ = 2 * 10 ^ 7 * X ^ 5 * (800 * S) * (1 / sc.e ^ 2) := by ring
      _ ≤ 2 * 10 ^ 7 * X ^ 5 * (800 * S) * X ^ 2 := by gcongr
      _ = 32 * 10 ^ 10 * X ^ 9 := by rw [hSdef]; ring
      _ ≤ 10 ^ 13 * X ^ 9 := by gcongr; norm_num
  set S₁ := sc.G + 10 * sc.T / sc.e + 4 with hS₁
  have hPowIdentity_264 : S₁ ≤ 15 * X ^ 2 := by linarith
  have hByIdentity_97 : 4 ≤ S₁ := by
    have : 0 ≤ 10 * sc.T / sc.e := by positivity
    linarith
  set S' := 40 * X ^ 2 with vecMulVecInProof_3
  have hHSIdentity : 0 < S' := by positivity
  set K' := sc.e ^ 2 / (800 * S') with maxSzpiroIndex_5
  have hAddNonnegIdentity : 0 < K' := by positivity
  have hMulIdentity_172 : √(8 * S' * K') = sc.e / 10 := by
    rw [maxSzpiroIndex_5, show 8 * S' * (sc.e ^ 2 / (800 * S')) = (sc.e / 10) ^ 2 by field_simp; ring]
    exact Real.sqrt_sq (by positivity)
  have hAddIdentity_147 : 2 * S₁ + 2 * δ ≤ S' := by linarith
  have logInProof_152 : 1 ≤ 2 * S₁ / δ := by rw [le_div_iff₀ hValueNonneg]; linarith
  have differentiableOnEqExp : Real.log (2 * S₁ / δ) ≤ 2 * S₁ / δ :=
    (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
  have hLogNonneg : 0 ≤ Real.log (2 * S₁ / δ) := Real.log_nonneg logInProof_152
  have hPowEqBy_261 : 2 * S₁ / δ ≤ 300 * X ^ 3 := by
    rw [hAddIdentity_8, div_div_eq_mul_div, show 2 * S₁ * 10 / sc.e = 20 * S₁ * (1 / sc.e) by ring]
    calc 20 * S₁ * (1 / sc.e) ≤ 20 * (15 * X ^ 2) * X := by gcongr
      _ = 300 * X ^ 3 := by ring
  have hB₁ : sc.G + 2000 * (√sc.T + 1) + 2000 * S₁ * Real.log (2 * S₁ / δ) ≤ 10 ^ 7 * X ^ 5 := by
    have : 2000 * S₁ * Real.log (2 * S₁ / δ) ≤ 2000 * (15 * X ^ 2) * (300 * X ^ 3) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hPowIdentity_264 (by norm_num)) (differentiableOnEqExp.trans hPowEqBy_261) hLogNonneg (by positivity)
    have h9Impl : 2000 * (15 * X ^ 2) * (300 * X ^ 3) = 9 * 10 ^ 6 * X ^ 5 := by ring
    linarith
  have hPowEqBy_171 : 2 * S' / δ ≤ 800 * X ^ 3 := by
    rw [hAddIdentity_8, div_div_eq_mul_div, show 2 * S' * 10 / sc.e = 20 * S' * (1 / sc.e) by ring]
    calc 20 * S' * (1 / sc.e) ≤ 20 * S' * X := by gcongr
      _ = 800 * X ^ 3 := by rw [vecMulVecInProof_3]; ring
  have hLtInProof_11 : (sc.G + 2000 * (√sc.T + 1) + 2000 * S₁ * Real.log (2 * S₁ / δ) +
      (sc.G + 2000 * (√sc.T + 1) + 2000 * S₁ * Real.log (2 * S₁ / δ)) + 2000 * S' * (2 * S' / δ)) /
      (K' * sc.ω.Λ) ≤ 1 / 10 := by
    rw [← div_div]
    refine ltOfLtOfLePowPosLe hMulLeMulLeftIdentity ?_ hΛ
    have hnum : sc.G + 2000 * (√sc.T + 1) + 2000 * S₁ * Real.log (2 * S₁ / δ) +
        (sc.G + 2000 * (√sc.T + 1) + 2000 * S₁ * Real.log (2 * S₁ / δ)) + 2000 * S' * (2 * S' / δ) ≤
        10 ^ 8 * X ^ 5 := by
      have : 2000 * S' * (2 * S' / δ) ≤ 64 * 10 ^ 6 * X ^ 5 := by
        calc 2000 * S' * (2 * S' / δ) ≤ 2000 * (40 * X ^ 2) * (800 * X ^ 3) := by rw [vecMulVecInProof_3]; gcongr
          _ = 64 * 10 ^ 6 * X ^ 5 := by ring
      linarith
    rw [maxSzpiroIndex_5, div_div_eq_mul_div]
    calc _ ≤ 10 ^ 8 * X ^ 5 * (800 * S') / sc.e ^ 2 := by gcongr
      _ = 10 ^ 8 * X ^ 5 * (800 * S') * (1 / sc.e ^ 2) := by ring
      _ ≤ 10 ^ 8 * X ^ 5 * (800 * S') * X ^ 2 := by gcongr
      _ = 32 * 10 ^ 11 * X ^ 9 := by rw [vecMulVecInProof_3]; ring
      _ ≤ 10 ^ 13 * X ^ 9 := by gcongr; norm_num
  have hdist := w.distLeSqrt hx₁ hx₂ hValueNonneg hAddIdentity_147 hAddIdentity_147 hAddNonnegIdentity sc.ω hfin (by linarith)
  rw [hMulIdentity_172] at hdist
  linarith

end ZeroFreeHalfPlane
