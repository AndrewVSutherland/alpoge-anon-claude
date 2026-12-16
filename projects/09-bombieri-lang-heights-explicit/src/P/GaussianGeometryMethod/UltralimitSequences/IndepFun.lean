module

public import P.GaussianGeometryEstimates.Ultralimits.IsBigOCompTendsto

@[expose] public section

open Filter Topology Asymptotics MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators

namespace ArithmeticProofFramework.Ultralimits.ILeSqrtOfSqLeTheory
open UltrafilterFilterAtTopUniformOnData IndexOfDiscreteTheory

variable {R : UltrafilterFilterAtTopUniformOnData} {σ : Type} [Fintype σ] [DecidableEq σ]

def indepFunInProof_2 (Q : ℕ → ℕ) (T X : submoduleProjectiveVarieties) : submoduleProjectiveVarieties := fun i ω => Q i * (T i ω / Q i) + X i ω % Q i

theorem locInProof_45 (Q : ℕ → ℕ) {T X : submoduleProjectiveVarieties} (locInProof_64 : ∀ i, Loc (T i)) (naturalInProof_3 : ∀ i, Loc (X i)) (i : ℕ) :
    Loc (indepFunInProof_2 Q T X i) :=
  ((locInProof_64 i).evalEqZero (naturalInProof_3 i)).comp fun c => (Q i : ℤ) * (c.1 / Q i) + c.2 % Q i

theorem zMOD (Q : ℕ → ℕ) (T X : submoduleProjectiveVarieties) (i ω) : X i ω ≡ indepFunInProof_2 Q T X i ω [ZMOD Q i] := by
  simp [indepFunInProof_2, Int.ModEq]

theorem realZMODCondition_8 {Q : ℕ → ℕ} {X X₂ : submoduleProjectiveVarieties} (h : R.RealZMODCondition Q X₂ X) (T : submoduleProjectiveVarieties) : R.RealZMODCondition Q X₂ (indepFunInProof_2 Q T X) :=
  FilterRealCondition.mono h (fun _ => measureReal_nonneg) fun i =>
    measureReal_mono fun ω hω hc => hω (hc.trans (zMOD Q T X i ω))

theorem realCondition_3 {Q : ℕ → ℕ} {X X₂ : submoduleProjectiveVarieties} (h : R.RealZMODCondition Q X₂ X) (T : submoduleProjectiveVarieties) :
    R.RealCondition_2 (indepFunInProof_2 Q T X₂) (indepFunInProof_2 Q T X) :=
  FilterRealCondition.mono h (fun _ => measureReal_nonneg) fun i =>
    measureReal_mono fun ω hω hc => hω (congrArg (Q i * (T i ω / Q i) + ·) hc)

theorem realZMODCondition_4 (Q : ℕ → ℕ) (X : submoduleProjectiveVarieties) : R.RealZMODCondition Q X X := by
  simpa [RealZMODCondition] using zeroGt

theorem realZMODCondition {Q : ℕ → ℕ} {X X₂ : submoduleProjectiveVarieties} (h : R.RealZMODCondition Q X X₂) : R.RealZMODCondition Q X₂ X :=
  FilterRealCondition.mono h (fun _ => measureReal_nonneg) fun _ => measureReal_mono fun _ hω hc => hω hc.symm

theorem realZMODConditionV {Q : ℕ → ℕ} {X Y Z : submoduleProjectiveVarieties} (h : R.RealZMODCondition Q X Y) (h' : R.RealZMODCondition Q Y Z) : R.RealZMODCondition Q X Z := by
  refine (FilterRealCondition.add h h').mono (fun _ => measureReal_nonneg) fun i => ?_
  refine (measureReal_mono fun ω hω => ?_).trans (measureReal_union_le _ _)
  by_contra hc
  simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_not] at hc
  exact hω (hc.1.trans hc.2)

theorem indepFunInProof_3 {ι γ : Type} [Fintype ι] [MeasurableSpace γ] {f : MixedSampleSpace → ℤ} {g : MixedSampleSpace → ι → ℤ} {g' : MixedSampleSpace → γ}
    (h : IndepFun f g productUniformMeasure) (F : (ι → ℤ) → γ) (e : ∀ ω, g' ω = F (g ω)) : IndepFun f g' productUniformMeasure := by
  rw [show g' = F ∘ g from funext e]
  exact h.comp measurable_id Measurable.of_discrete

theorem locExpGt {τ : Type} [Fintype τ] {X T : submoduleProjectiveVarieties} {x} {V : τ → submoduleProjectiveVarieties} (hX : R.MeasureUniformOnCondition X x) (hT : R.MeasureUniformOnCondition T x)
    (l : ∀ β i, Loc (V β i)) (indepInProof_41 : R.ProdRealCondition X V) (hi : ∀ i, IndepFun (T i) (fun ω => (X i ω, fun β => V β i ω)) productUniformMeasure)
    {Q : ℕ → ℕ} (hQ : ∀ᶠ i in (R.U : Filter ℕ), 1 ≤ Q i ∧ R.J i * Q i ≤ Real.exp (x i)) :
    R.MeasureUniformOnCondition (indepFunInProof_2 Q T X) x ∧ R.ProdRealCondition (indepFunInProof_2 Q T X) V := by
  have locInProof_64 : ∀ i, Loc (T i) := hT.1 ()
  have naturalInProof_3 : ∀ i, Loc (X i) := hX.1 ()
  have hj : MeasureProdCondition R X x V := fIdentityLocIff hX indepInProof_41
  have hn := expGt_6 (hQ.mono fun _ h => h.2)
  exact measureFIdentityFIdentity (Z₁ := fun i ω => T i ω / Q i) (Z₀ := fun i ω => X i ω % Q i) (V := V)
    (fun i => (locInProof_64 i).comp (· / (Q i : ℤ))) (fun i => (naturalInProof_3 i).comp (· % (Q i : ℤ))) l (hX.2.1 ()) Q hQ
    (FilterRealCondition.mono' ((hT.measureGt.add hn).add (FilterRealCondition.add hj hn)) (Eventually.of_forall fun _ => valueNonneg_27 _ _)
      (hQ.mono fun i hQ => prodLeMeasure (locInProof_64 i) (naturalInProof_3 i) (ResidueGeometry.Loc.productSubmodules fun β => l β i) (x i) hQ.1 (hi i)))

theorem updateInProof_9 {A : σ → submoduleProjectiveVarieties} {z} (h : R.LocMeasureCondition_2 A z) (α : σ) {X : submoduleProjectiveVarieties} (hX : R.MeasureUniformOnCondition X (z α))
    (hi : R.ProdRealCondition X fun β : {β // β ≠ α} => A β) : R.LocMeasureCondition_2 (Function.update A α X) z := by
  have h₂ := ((h.comp (Function.Embedding.subtype (· ≠ α))).option hX hi).comp
    (Equiv.optionSubtypeNe α).symm.toEmbedding
  convert h₂ using 1 <;> funext β <;> by_cases hβ : β = α <;> simp [hβ]

theorem updateInProof_10 {A : σ → submoduleProjectiveVarieties} {z} (h : R.LocMeasureCondition_2 A z) (α : σ) {T : submoduleProjectiveVarieties} (hT : R.MeasureUniformOnCondition T (z α))
    (hi : ∀ i, IndepFun (T i) (fun ω β => A β i ω) productUniformMeasure) {Q : ℕ → ℕ}
    (hQ : ∀ᶠ i in (R.U : Filter ℕ), 1 ≤ Q i ∧ R.J i * Q i ≤ Real.exp (z α i)) :
    R.LocMeasureCondition_2 (Function.update A α (indepFunInProof_2 Q T (A α))) z := by
  have h₃ := locExpGt (V := fun β : {β // β ≠ α} => A β) (h.addGtLog α) hT (fun β => h.1 β)
    (h.measureGtMono α Subtype.val fun β => β.2)
    (fun i => indepFunInProof_3 (hi i) (fun v => (v α, fun β : {β // β ≠ α} => v β)) fun _ => rfl) hQ
  exact updateInProof_9 h α h₃.1 h₃.2

theorem updateInProof_11 {A : σ → submoduleProjectiveVarieties} {z} {α : σ} {X X' : submoduleProjectiveVarieties} (h : R.LocMeasureCondition_2 (Function.update A α X) z)
    (l : ∀ i, Loc (X' i)) (e : R.RealCondition_2 X X') : R.LocMeasureCondition_2 (Function.update A α X') z := by
  have l' : ∀ β i, Loc (Function.update A α X' β i) := fun β => by
    by_cases hβ : β = α
    · rwa [hβ, Function.update_self]
    · simpa only [Function.update_of_ne hβ] using h.1 β
  refine h.monoValueNonneg_2 l' (monoValueNonneg_3 h.1 l' fun β => ?_)
  by_cases hβ : β = α
  · rwa [hβ, Function.update_self, Function.update_self]
  · rw [Function.update_of_ne hβ, Function.update_of_ne hβ]
    exact RealCondition_2.reflImpl _

omit [Fintype σ] in
theorem piecewiseIdentity {s : Finset σ} {α : σ} (hα : α ∉ s) (C A : σ → submoduleProjectiveVarieties) (X : submoduleProjectiveVarieties) :
    s.piecewise (Function.update C α X) A = s.piecewise C A :=
  s.piecewise_congr (fun _ hβ => Function.update_of_ne (ne_of_mem_of_not_mem hβ hα) _ _) fun _ _ => rfl

theorem insertPiecewise {A C : σ → submoduleProjectiveVarieties} {z} {t : Finset σ} {α : σ}
    (h : ∀ s ⊆ t, R.LocMeasureCondition_2 (s.piecewise C A) z) {T : submoduleProjectiveVarieties} (hT : R.MeasureUniformOnCondition T (z α))
    (hi : ∀ i, IndepFun (T i) (fun ω β => Sum.elim C A β i ω) productUniformMeasure) {Q : ℕ → ℕ}
    (hQ : ∀ᶠ i in (R.U : Filter ℕ), 1 ≤ Q i ∧ R.J i * Q i ≤ Real.exp (z α i)) {X : submoduleProjectiveVarieties} (naturalInProof_3 : ∀ i, Loc (X i))
    (hX : R.RealZMODCondition Q (A α) X) :
    ∀ s ⊆ insert α t, R.LocMeasureCondition_2 (s.piecewise (Function.update C α (indepFunInProof_2 Q T X)) A) z := by
  intro s hs
  have hs' : s.erase α ⊆ t := Finset.subset_insert_iff.1 hs
  by_cases hAddIdentity_19 : α ∈ s
  · have out : α ∉ s.erase α := s.notMem_erase α
    have ind : ∀ i, IndepFun (T i) (fun ω β => (s.erase α).piecewise C A β i ω) productUniformMeasure := fun i => by
      refine indepFunInProof_3 (hi i) (fun v => (s.erase α).piecewise (v ∘ .inl) (v ∘ .inr)) fun ω => funext fun β => ?_
      by_cases hβ : β ∈ s.erase α
      · simp only [Finset.piecewise_eq_of_mem _ _ _ hβ, Function.comp_apply, Sum.elim_inl]
      · simp only [Finset.piecewise_eq_of_notMem _ _ _ hβ, Function.comp_apply, Sum.elim_inr]
    have one := updateInProof_10 (h _ hs') α hT ind hQ
    rw [Finset.piecewise_eq_of_notMem _ _ _ out] at one
    rw [← Finset.insert_erase hAddIdentity_19, Finset.piecewise_insert, Function.update_self, piecewiseIdentity out]
    exact updateInProof_11 one (locInProof_45 Q (hT.1 ()) naturalInProof_3) (realCondition_3 hX T)
  · rw [piecewiseIdentity hAddIdentity_19]
    exact h s (Finset.erase_eq_of_notMem hAddIdentity_19 ▸ hs')

theorem locSubsetPiecewise {Z Z₂ : σ → submoduleProjectiveVarieties} {z} (h : R.LocMeasureCondition_2 Z z) (h₂ : R.LocMeasureCondition_2 Z₂ z) (Q : σ → ℕ → ℕ)
    (hQ : ∀ α, ∀ᶠ i in (R.U : Filter ℕ), 1 ≤ Q α i ∧ R.J i * Q α i ≤ Real.exp (z α i))
    (hc : ∀ α, R.RealZMODCondition (Q α) (Z α) (Z₂ α)) (t : Finset σ) :
    ∃ C : σ → submoduleProjectiveVarieties, (∀ α i, Loc (C α i)) ∧ (∀ α, R.RealZMODCondition (Q α) (Z α) (C α)) ∧
      (∀ s ⊆ t, R.LocMeasureCondition_2 (s.piecewise C Z) z) ∧ ∀ s ⊆ t, R.LocMeasureCondition_2 (s.piecewise C Z₂) z := by
  induction t using Finset.induction_on with
  | empty =>
    refine ⟨Z, h.1, fun α => realZMODCondition_4 _ _, fun s hs => ?_, fun s hs => ?_⟩ <;>
      rwa [Finset.subset_empty.1 hs, Finset.piecewise_empty]
  | insert α t hα ih =>
    obtain ⟨C, hLinearMapEqInfLeLeft, mvPolynomialBound, hZImpl, hZNotMemLattice⟩ := ih
    have l : ∀ β i, Loc (Sum.elim C (Sum.elim Z Z₂) β i) := by
      rintro (β | β | β)
      exacts [hLinearMapEqInfLeLeft β, h.1 β, h₂.1 β]
    obtain ⟨T, hT, hi⟩ := indepFunGt l (h.2.1 α)
    have ind : ∀ (e : σ → σ ⊕ σ) (i : ℕ), IndepFun (T i) (fun ω β => Sum.elim C (Sum.elim Z Z₂ ∘ e) β i ω) productUniformMeasure :=
      fun e i => indepFunInProof_3 (hi i) (fun v β => v (β.map id e)) fun ω => funext fun β => by cases β <;> rfl
    refine ⟨Function.update C α (indepFunInProof_2 (Q α) T (Z α)), fun β => ?_, fun β => ?_,
      insertPiecewise hZImpl hT (ind .inl) (hQ α) (h.1 α) (realZMODCondition_4 _ _),
      insertPiecewise hZNotMemLattice hT (ind .inr) (hQ α) (h.1 α) (realZMODCondition (hc α))⟩ <;> by_cases hβ : β = α
    · rw [hβ, Function.update_self]
      exact locInProof_45 _ (hT.1 ()) (h.1 α)
    · rw [Function.update_of_ne hβ]
      exact hLinearMapEqInfLeLeft β
    · rw [hβ, Function.update_self]
      exact realZMODCondition_8 (realZMODCondition_4 _ _) T
    · rw [Function.update_of_ne hβ]
      exact mvPolynomialBound β

end ArithmeticProofFramework.Ultralimits.ILeSqrtOfSqLeTheory
