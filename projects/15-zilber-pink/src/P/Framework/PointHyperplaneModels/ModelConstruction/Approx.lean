module

public import P.Framework.PointHyperplaneModels.ModelAxioms.Const
public import P.Framework.PointHyperplaneModels.ModelAxioms.IsPointHyperplaneModel
import P.Framework.PointHyperplaneModels.ModelAxioms.AppLeRec
import P.Framework.PointHyperplaneModels.ModelAxioms.ExistsZModFix

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.ResidueGeometry
open RadialMetricAction IsCompleteCAT0

variable {K : Type} [Field K] {G : Type} [Group G] {p : ℕ} [Fact p.Prime]
def approx (p : ℕ) [Fact p.Prime] (ι : ℕ ↪ ℕ) : ℕ → eventuallyFixingGL p := (tendstoIdentity ι).choose
structure ArithmeticCondition_19 (ι : ℕ ↪ ℕ) (S T : MetricSpaceCountablePolynomialDep K (eventuallyFixingGL p)) where
  E : Ext S T
  E' : Ext S (T.finrankBound (valuationEqOne_7 p ι))
  hMatrixEqT : ∀ x y t, (∀ᶠ n in atTop, conePairing (S.src.a.smul (approx p ι n) x) y = t) →
    conePairing (E'.i.linearMapIff x) (E.i.linearMapIff y) = t
  hMatrixEqT_2 : ∀ x y t, (∀ᶠ n in atTop, conePairing (S.tgt.a.smul (approx p ι n) x) y = t) →
    conePairing (E'.i'.linearMapIff x) (E.i'.linearMapIff y) = t
private theorem atTopMatrix_2 {M Ω : FiniteMassSubmoduleSystem.{0} K} (U : LieFinrankCondition (hyperfilter ℕ) (fun _ => M) Ω) (one : M.mass = 1)
    {x : ℕ → M.F} (hx : valuationPrimes (hyperfilter ℕ) (N := fun _ => M) x) (y : M.F) {t : ℝ}
    (h : ∀ᶠ n in atTop, conePairing (x n) y = t) : conePairing (U.lim x) (U.lim fun _ => y) = t :=
  tendsto_nhds_unique (U.tendstoGtLim (fun _ => one) hx (valuationPrimes.const y))
    (tendsto_const_nhds.congr' (Eventually.mono (Nat.hyperfilter_le_atTop h) fun _ e => e.symm))
theorem logBound_8 (ι : ℕ ↪ ℕ) (S : MetricSpaceCountablePolynomialDep K (eventuallyFixingGL p)) : ∃ T, Nonempty (ArithmeticCondition_19 ι S T) := by
  obtain ⟨T, ⟨E⟩⟩ := existsDiagAct (hyperfilter ℕ) S
  have hc (g : eventuallyFixingGL p) : ∀ᶠ n in (hyperfilter ℕ : Filter ℕ),
      approx p ι n * g * (approx p ι n)⁻¹ = valuationEqOne_7 p ι g := Nat.hyperfilter_le_atTop
        ((tendstoIdentity ι).choose_spec.2.2.1 g)
  obtain ⟨j, hj⟩ := BiInfCongrLeRecTheory.isCoprimeIdentity ⟨E.U, E.act⟩ (approx p ι) (valuationEqOne_7 p ι) hc
  obtain ⟨j', hj'⟩ := BiInfCongrLeRecTheory.isCoprimeIdentity ⟨E.U', E.act'⟩ (approx p ι) (valuationEqOne_7 p ι) hc
  refine ⟨T, ⟨E.toExt, ⟨j, j', fun x => ?_⟩, fun x y t h => ?_, fun x y t h => ?_⟩⟩
  · change T.d.linearMapIff (j.linearMapIff x) = j'.linearMapIff (S.d.linearMapIff x)
    rw [(hj x).2, E.limIdentity_5 (hj x).1, (hj' _).2]
    simp only [ZModSubAppLeComapData.zModEq]
  · show conePairing (j.linearMapIff x) _ = t
    rw [(hj x).2, E.limIdentity_6]; exact atTopMatrix_2 E.U S.src.one (hj x).1 y h
  · show conePairing (j'.linearMapIff x) _ = t
    rw [(hj' x).2, E.limIdentity_4]; exact atTopMatrix_2 E.U' S.tgt.one (hj' x).1 y h
section NumberFieldGenusCondition_3
variable {ι : ℕ ↪ ℕ} {O P : FamIsClosedIInterData K (eventuallyFixingGL p)} (i : SubAppZModLeComapData O.a P.a)
  (j : SubAppZModLeComapData O.a (P.a.comp (valuationEqOne_7 p ι)))
  (h : ∀ x y t, (∀ᶠ n in atTop, conePairing (O.a.smul (approx p ι n) x) y = t) → conePairing (j.linearMapIff x) (i.linearMapIff y) = t)
include h
private theorem prodMonoEq {x y} (e : ∀ᶠ n in atTop, O.a.smul (approx p ι n) x = y) :
    j.linearMapIff x = i.linearMapIff y := by
  obtain ⟨n, hn⟩ := e.exists
  have hxy : conePairing (j.linearMapIff x) (i.linearMapIff y) = conePairing y y := h x y _ (e.mono fun m hm => by rw [hm])
  have hx : conePairing (j.linearMapIff x) (j.linearMapIff x) = conePairing y y :=
    (matrixIdentity_20 _ _ x x).trans (hn ▸ (matrixIdentity_20 _ _ x x).symm)
  have hy : conePairing (i.linearMapIff y) (i.linearMapIff y) = conePairing y y := matrixIdentity_20 _ _ y y
  simp only [conePairing, dist_self] at hx hy hxy
  exact dist_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (by linarith))
private theorem eqvFinrankBound_2 (X : PointHyperplaneModel O.a) : (X.topNullCondition j).Eqv ((X.topNullCondition i).finrankBound ι) := by
  refine ⟨prodMonoEq i j h ?_, prodMonoEq i j h ?_⟩ <;> unfold approx
  · filter_upwards [(tendstoIdentity ι).choose_spec.1 (e p 0)] with n hn
    rw [X.smul_F _ _ (valueNeZero_3 0), hn]
  · filter_upwards [(tendstoIdentity ι).choose_spec.2.1 _ (eventuallyGtAtTopMono (p := p) 0)] with n hn
    rw [X.smul_H _ _ (eventuallyGtAtTopMono 0)]
    exact congrArg X.H hn
end NumberFieldGenusCondition_3
private theorem matrixIdentity_552 {M : FiniteMassSubmoduleSystem.{0} K} (a : Action G M) (g : G) (x y : M.F) :
    conePairing (a.smul g x) y = conePairing x (a.smul g⁻¹ y) := by
  conv_lhs => rw [← a.xIdentity_9 y, ← mul_inv_cancel g, a.mulIdentity_47]
  exact matrixIdentity_20 _ _ x _
namespace ArithmeticCondition_19
variable {ι : ℕ ↪ ℕ} {S T : MetricSpaceCountablePolynomialDep K (eventuallyFixingGL p)} (σ : ArithmeticCondition_19 ι S T)
theorem comapAlgebraMap_2 (X : PointHyperplaneModel S.src.a) : (X.topNullCondition σ.E'.i).Eqv ((X.topNullCondition σ.E.i).finrankBound ι) :=
  eqvFinrankBound_2 σ.E.i σ.E'.i σ.hMatrixEqT X
theorem eqvFinrankBound (X : PointHyperplaneModel S.tgt.a) : (X.topNullCondition σ.E'.i').Eqv ((X.topNullCondition σ.E.i').finrankBound ι) :=
  eqvFinrankBound_2 σ.E.i' σ.E'.i' σ.hMatrixEqT_2 X
theorem appInProof_2 (X : PointHyperplaneModel S.src.a) (n : ℕ) (A : S.src.M.Sub Unit)
    (h : ∀ v ψ, coordFunctional p n v = 0 → IsNonzeroFinitelySupported p ψ → ψ v ≠ 0 → L2Filtration.PairingsCancelAt (X.F v) (X.H ψ) A) (v ψ)
    (hvImpl : coordFunctional p (ι n) v = 0) (hψ : IsNonzeroFinitelySupported p ψ) (h' : ψ v ≠ 0) :
    L2Filtration.PairingsCancelAt ((X.topNullCondition σ.E.i).F v) ((X.topNullCondition σ.E.i).H ψ) (σ.E'.i.hom.app Unit A) := by
  have zero : ∀ᶠ m in atTop, conePairing (S.src.a.smul (approx p ι m) (L2Filtration.ofLatticeElement A)) (X.F v) = 0 ∧
      conePairing (S.src.a.smul (approx p ι m) (L2Filtration.ofLatticeElement A)) (X.H ψ) = 0 := by
    unfold approx
    filter_upwards [(tendstoIdentity ι).choose_spec.2.1 _ (eventuallyGtAtTopMono (p := p) n)] with m hm
    generalize (tendstoIdentity (p := p) ι).choose m = g at hm ⊢
    have hv0Impl : v ≠ 0 := fun e => h' (by rw [e, map_zero])
    have hw : coordFunctional p n ((g⁻¹ : eventuallyFixingGL p).1 v) = 0 := by
      change toLinearMapOnePoint g (coordFunctional p n) v = 0
      rw [hm, finsuppLapplyIdentity, hvImpl]
    have hw' : toLinearMapOnePoint g⁻¹ ψ ((g⁻¹ : eventuallyFixingGL p).1 v) ≠ 0 := by
      change ψ ((g⁻¹ : eventuallyFixingGL p).1.symm ((g⁻¹ : eventuallyFixingGL p).1 v)) ≠ 0
      rwa [LinearEquiv.symm_apply_apply]
    rw [matrixIdentity_552, matrixIdentity_552, X.smul_F _ _ hv0Impl, X.smul_H _ _ hψ]
    exact X.matrixIdentity_184 (.inr (eventuallyGtAtTopMono n)) h hw (hψ.toLinearMapOnePoint _) hw'
  have hA : L2Filtration.ofLatticeElement (σ.E'.i.hom.app Unit A) = σ.E'.i.linearMapIff (L2Filtration.ofLatticeElement A) := (coneEqApp_2 _ _ A).symm
  change conePairing _ (σ.E.i.linearMapIff _) + conePairing _ (σ.E.i.linearMapIff _) = 0
  rw [hA, σ.hMatrixEqT _ _ _ (zero.mono fun _ e => e.1),
    σ.hMatrixEqT _ _ _ (zero.mono fun _ e => e.2), add_zero]
end ArithmeticCondition_19
def SubAppZModLeComapData.extFinrankBound {M N : FiniteMassSubmoduleSystem.{0} K} {a : Action (eventuallyFixingGL p) M} {b : Action (eventuallyFixingGL p) N}
    (i : SubAppZModLeComapData (a.comp (rankLeMinpoly p)) b) : SubAppZModLeComapData a (b.comp (rankLeMinpoly p)) where
  hom := i.hom
  logLeNatAbs := i.logLeNatAbs
  zMod_5 g ι _ S := by
    have h := i.zMod_5 (rankLeMinpoly p g) ι S
    simp only [Action.comp, starEqV] at h
    exact h
def Ext.extFinrankBound {S T : MetricSpaceCountablePolynomialDep K (eventuallyFixingGL p)} (E : Ext (S.finrankBound (rankLeMinpoly p)) T) : Ext S (T.finrankBound (rankLeMinpoly p)) :=
  ⟨E.i.extFinrankBound, E.i'.extFinrankBound, E.comm⟩
theorem existsZModFix (O : FamIsClosedIInterData K G) (V : O.M.F) (hV : ∀ g, O.a.smul g V = V) :
    ∃ (O' : FamIsClosedIInterData K G) (c : ZModSubAppLeComapData O.a O'.a) (V' : O'.M.F),
      FiniteMassSubmoduleSystem.TopComapBoundLowIdentityCastSuccLe c.toLaxHom V V' ∧ ∀ g, O'.a.smul g V' = V' :=
  DistLeCoePosTheory.existsZModFix O V hV
theorem topDistIdentity {M N : FiniteMassSubmoduleSystem.{0} K} {c : FiniteMassSubmoduleSystem.LaxHom M N} {V V'} (h : FiniteMassSubmoduleSystem.TopComapBoundLowIdentityCastSuccLe c V V')
    {x x' : M.F} (ho : L2Filtration.IsOpposite x x') (hk : L2Filtration.PairingsCancelOnSteps x x' V) : L2Filtration.IsOpposite (c.mapFiltration x) (c.mapFiltration x') ∧
      L2Filtration.PairingsCancelOnSteps (c.mapFiltration x) (c.mapFiltration x') (c.mapFiltration V) ∧ L2Filtration.PairingsCancelOnSteps (c.mapFiltration x) (c.mapFiltration x') V' :=
  DistLeCoePosTheory.topDistIdentity h ho hk
theorem existsExtSrc (S : MetricSpaceCountablePolynomialDep K G) (b b' : S.src.M.F) (h : L2Filtration.IsOpposite (S.d.linearMapIff b) (S.d.linearMapIff b'))
    (hb : ∀ g, S.src.a.smul g b = b) (hb' : ∀ g, S.src.a.smul g b' = b') :
    ∃ (T : MetricSpaceCountablePolynomialDep K G) (E : Ext S T) (c : ZModSubAppLeComapData S.src.a T.src.a),
      FiniteMassSubmoduleSystem.TopComapBoundLowIdentityCastSuccLe c.toLaxHom b (E.i.linearMapIff b') ∧ (∀ x, L2Filtration.PairingsCancelOnSteps b b' x → c.linearMapIff x = E.i.linearMapIff x) ∧
      ∀ x, conePairing (S.d.linearMapIff x) (S.d.linearMapIff b) ≤ conePairing x b → L2Filtration.PairingsCancelOnSteps (S.d.linearMapIff b) (S.d.linearMapIff b') (S.d.linearMapIff x) →
        T.d.linearMapIff (c.linearMapIff x) = E.i'.linearMapIff (S.d.linearMapIff x) :=
  DistLeCoePosTheory.existsExtSrc S b b' h hb hb'
theorem evalEqTotalDegree (O : ℕ → FamIsClosedIInterData K G) (d : ∀ n, ZModSubAppLeComapData (O n).a (O (n + 1)).a) :
    ∃ (Ω : FamIsClosedIInterData K G) (l : ∀ n, ZModSubAppLeComapData (O n).a Ω.a),
      (∀ n x, (l (n + 1)).linearMapIff ((d n).linearMapIff x) = (l n).linearMapIff x) ∧
      ∀ (n : ℕ) (x y : ∀ m, (O m).M.F) (t : ℝ),
        (∀ m ≥ n, x (m + 1) = (d m).linearMapIff (x m) ∧ y (m + 1) = (d m).linearMapIff (y m) ∧ conePairing (x m) (y m) = t) →
        conePairing ((l n).linearMapIff (x n)) ((l n).linearMapIff (y n)) = t :=
  BiInfCongrLeRecTheory.evalEqTotalDegree O d
theorem extEqApp (S : ℕ → MetricSpaceCountablePolynomialDep K G) (E : ∀ n, Ext (S n) (S (n + 1))) :
    ∃ (T : MetricSpaceCountablePolynomialDep K G) (l : ∀ n, Ext (S n) T), ∀ n,
      (∀ ι [Fintype ι] A, (l (n + 1)).i.hom.app ι ((E n).i.hom.app ι A) = (l n).i.hom.app ι A) ∧
      ∀ ι [Fintype ι] A, (l (n + 1)).i'.hom.app ι ((E n).i'.hom.app ι A) = (l n).i'.hom.app ι A :=
  BiInfCongrLeRecTheory.extEqApp S E

end ArithmeticProofFramework.ResidueGeometry
