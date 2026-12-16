module
public import P.GaussianGeometryMethod.UltralimitSequences.UpdateIdentity

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators

namespace ArithmeticProofFramework.Ultralimits.AsymptoticsUpdateTheory

open ConeActMulActionDepthData

variable {R : UltrafilterFilterAtTopUniformOnData} {a b c : ℕ → ℕ} (W : DistGtValuationSubringFilterDepth R a b c)
variable {σ : Type} [Fintype σ] [DecidableEq σ] {Z : σ → submoduleProjectiveVarieties} {z : σ → ℕ → ℝ} {α γ : σ} {u : ℕ → ℕ}

theorem subfieldGt_3 (hZImpl : R.LocMeasureCondition_2 Z z) (hNeInProof : α ≠ γ) {L Y : submoduleProjectiveVarieties} (hL : ∀ i, Loc (L i)) (hY : ∀ i, Loc (Y i))
    {p q : ℝ} (h : R.subfieldInProof_2 (Sum.elim (fun _ : Unit => L) (Sum.elim (fun _ : Unit => Y) fun δ : TopGoodCutEqnData α γ => Z δ))
      (Sum.elim (fun _ => p) (Sum.elim (fun _ => q) fun δ => R.logHeightLeFinrank_2 (z δ)))) :
    R.subfieldInProof_2 (Function.update (Function.update Z γ Y) α L)
      (Function.update (Function.update (fun δ => R.logHeightLeFinrank_2 (z δ)) γ q) α p) := by
  have hl : ∀ (δ : Unit ⊕ Unit ⊕ TopGoodCutEqnData α γ) i,
      Loc (Sum.elim (fun _ : Unit => L) (Sum.elim (fun _ : Unit => Y) fun δ : TopGoodCutEqnData α γ => Z δ) δ i) := by
    rintro (_ | _ | δ) i
    exacts [hL i, hY i, hZImpl.1 δ i]
  have hc := h.comp hl (split hNeInProof).symm.toEmbedding
  rwa [elimEqUpdate hNeInProof L Y Z, elimEqUpdate hNeInProof p q fun δ => R.logHeightLeFinrank_2 (z δ)] at hc

theorem finIdentity_4 (hn : 0 < R.n) (h : (valuationSubringInProof.fin u).SubringLamCondition R) (hZImpl : R.LocMeasureCondition_2 Z z) (hNeInProof : α ≠ γ)
    (hP : R.IsCMCondition (fun _ : Unit => Z α) (fun _ => Z γ) (fun δ : TopGoodCutEqnData α γ => Z δ) (z α) (z γ) (fun δ => z δ) u)
    {w : σ × Fin R.n → ℝ≥0} (hw : SubMembershipCondition (fun j => w (α, j)) fun j => w (γ, j)) :
    W.ν (.fin u) (W.K (Function.update Z α (Z α + coeffEqSupport u • Z γ)) w) = W.ν (.fin u) (W.K Z w) := by
  obtain ⟨hdt, heightLeFinrank, -, hIntermediateFieldMembership⟩ := hP.logIdentity_32
  have hi : R.MeasureUniformOnCondition_2 (Function.update (Function.update Z γ (Z γ)) α (Z α + coeffEqSupport u • Z γ)) := by
    have hs := hZImpl.cardCompTendsto.mvPolynomialDvdAeval hZImpl.1 hNeInProof (β := 1) (χ := coeffEqSupport u) (UltrafilterFilterAtTopUniformOnData.cGt 1)
      (Filter.Eventually.of_forall fun i => by simp)
    rw [one_smul] at hs
    rwa [Function.update_eq_self]
  have hu := subfieldGt_3 hZImpl hNeInProof ((hP.addGtLog_3 ()).1 ()) (hZImpl.1 γ) hP.subfieldGtElim
  exact updateIdentity_9 W hn h hP.depth hZImpl hNeInProof (hP.idealQuotient.mono fun i hi => hi.ge) heightLeFinrank hdt hw
    (hP.addGtLog_3 ()) hIntermediateFieldMembership (hZImpl.addGtLog γ) rfl rfl hi hu (by rw [Function.update_eq_self])

theorem infIdentity_3 (hn : 0 < R.n) (h : (valuationSubringInProof.inf u).SubringLamCondition R) (hZImpl : R.LocMeasureCondition_2 Z z) (hNeInProof : α ≠ γ)
    (hP : R.IsCMCondition (fun _ : Unit => Z α) (fun _ => Z γ) (fun δ : TopGoodCutEqnData α γ => Z δ) (z α) (z γ) (fun δ => z δ) u)
    {w : σ × Fin R.n → ℝ≥0} (hw : SubMembershipCondition (fun j => w (α, j)) fun j => w (γ, j)) :
    W.ν (.inf u) (W.K (Function.update Z α (coeffEqSupport u • Z α + Z γ)) w) = W.ν (.inf u) (W.K Z w) := by
  obtain ⟨hdt, heightLeFinrank, hIntermediateFieldMembership, -⟩ := hP.logIdentity_32
  have hL := hP.addGtLog_2 ()
  set F := Function.update (Function.update Z γ (Z α)) α (coeffEqSupport u • Z α + Z γ) with hArgIdentity
  have hswap : Z ∘ (Equiv.swap α γ).toEmbedding = Function.update (Function.update Z γ (Z α)) α (Z γ) := by
    funext δ
    by_cases hα : δ = α
    · subst hα; simp
    by_cases hγ : δ = γ
    · subst hγ; simp [Function.update_of_ne hNeInProof.symm]
    · simp [Function.update_of_ne hα, Function.update_of_ne hγ, Equiv.swap_apply_of_ne_of_ne hα hγ]
  have hi : R.MeasureUniformOnCondition_2 F := by
    have hc := hZImpl.cardCompTendsto.comp hZImpl.1 (Equiv.swap α γ).toEmbedding
    rw [hswap] at hc
    have hs := hc.mvPolynomialDvdAeval (fun δ i => ?_) hNeInProof (β := 1) (χ := coeffEqSupport u) (UltrafilterFilterAtTopUniformOnData.cGt 1)
      (Filter.Eventually.of_forall fun i => by simp)
    · rwa [Function.update_self, Function.update_of_ne hNeInProof.symm, Function.update_self, one_smul, add_comm,
        Function.update_idem] at hs
    · by_cases hα : δ = α
      · subst hα; rw [Function.update_self]; exact hZImpl.1 γ i
      by_cases hγ : δ = γ
      · subst hγ; rw [Function.update_of_ne hα, Function.update_self]; exact hZImpl.1 α i
      · rw [Function.update_of_ne hα, Function.update_of_ne hγ]; exact hZImpl.1 δ i
  have hFs : ∀ δ, ∃ y, R.MeasureUniformOnCondition (F δ) y := by
    intro δ
    by_cases hα : δ = α
    · subst hα; exact ⟨_, by rw [hArgIdentity, Function.update_self]; exact hL⟩
    by_cases hγ : δ = γ
    · subst hγ; exact ⟨_, by rw [hArgIdentity, Function.update_of_ne hα, Function.update_self]; exact hZImpl.addGtLog α⟩
    · exact ⟨_, by rw [hArgIdentity, Function.update_of_ne hα, Function.update_of_ne hγ]; exact hZImpl.addGtLog δ⟩
  have e2 : (-coeffEqSupport u) • F γ + (1 : uniformOnInProof) • F α = Z γ := by
    rw [hArgIdentity, Function.update_of_ne hNeInProof.symm, Function.update_self, Function.update_self]
    funext i ω
    change -((u i : ℤ)) * Z α i ω + 1 * ((u i : ℤ) * Z α i ω + Z γ i ω) = Z γ i ω
    ring
  have e3Impl : Function.update F γ ((-coeffEqSupport u) • F γ + (1 : uniformOnInProof) • F α) =
      Function.update Z α (coeffEqSupport u • Z α + Z γ) := by
    rw [e2, hArgIdentity, Function.update_comm hNeInProof.symm, Function.update_idem]
    exact Function.update_eq_self_iff.2 (Function.update_of_ne hNeInProof.symm _ _).symm
  have hK : W.K (Function.update Z α (coeffEqSupport u • Z α + Z γ)) w = W.K F w := by
    rw [← e3Impl]
    refine W.updateIdentity_2 F γ α (-coeffEqSupport u) 1 w hNeInProof.symm hFs hi h.2.1.existsCharZeroIsAlgClosed (UltrafilterFilterAtTopUniformOnData.cGt 1)
      (h.1.mono fun i hi => ?_) ⟨z γ, by rw [e2]; exact hZImpl.addGtLog γ⟩ fun l => (hw l).1
    have hi' : 2 ≤ u i := hi
    change -((u i : ℤ)) ≠ 0
    omega
  have hu := subfieldGt_3 hZImpl hNeInProof (hL.1 ()) (hZImpl.1 α) hP.subfieldGtElim_3
  exact updateIdentity_9 W hn h hP.depth hZImpl hNeInProof (hP.idealQuotient.mono fun i hi => hi.ge) heightLeFinrank hdt hw
    hL hIntermediateFieldMembership (hZImpl.addGtLog α) heightLeFinrank rfl hi hu hK

end ArithmeticProofFramework.Ultralimits.AsymptoticsUpdateTheory
