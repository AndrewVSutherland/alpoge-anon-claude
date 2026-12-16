module

public import P.GaussianGeometryMethod.RandomIntegerVariables.PairwiseGtDisjoint
public import P.GaussianGeometryMethod.RandomIntegerVariables.Polynomial

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators

namespace ArithmeticProofFramework.Ultralimits

namespace UltrafilterFilterAtTopUniformOnData
open IndexOfDiscreteTheory
variable {R : UltrafilterFilterAtTopUniformOnData} {σ τ : Type} [Fintype σ] [Fintype τ]
theorem addGt_9 {Z : submoduleProjectiveVarieties} {z} {V : τ → submoduleProjectiveVarieties} (h : R.MeasureUniformOnCondition Z z)
    (l : ∀ β i, Loc (V β i)) (hi : R.ProdRealCondition Z V) (f : ℕ → (τ → ℤ) → ℤ)
    (hb : ∃ C : ℝ, R.BelowInProof (fun i ω => f i fun β => V β i ω) fun i => C * Real.exp (z i) / R.J i) :
    R.MeasureUniformOnCondition (fun i ω => Z i ω + f i fun β => V β i ω) z ∧
      R.ProdRealCondition (fun i ω => Z i ω + f i fun β => V β i ω) V := by
  obtain ⟨C, hC⟩ := hb
  obtain ⟨l₀, hz, -⟩ := locIff_2.1 h
  have locFinrankCondition : ∀ i, Loc fun ω β => V β i ω := fun i => ResidueGeometry.Loc.productSubmodules fun β => l β i
  refine MeasureProdCondition.measureFIdentity (fIdentity_5 (FilterRealCondition.add (fIdentityLocIff h hi)
    (FilterRealCondition.add (mulOneDivIsBigOReflGt (2 * |C|)) hC)) (fun _ => valueNonneg_27 _ _) ?_)
    (fun i => ((l₀ i).evalEqZero (locFinrankCondition i)).comp fun c => c.1 + f i c.2) l hz
  filter_upwards [valuePos_18] with i hJImpl
  refine (measureBound_3 (l₀ i) (locFinrankCondition i) (z i) (f i) (C * Real.exp (z i) / R.J i)).trans_eq ?_
  rw [abs_div, abs_mul, abs_of_pos (Real.exp_pos _), abs_of_pos hJImpl]
  congr 2
  field_simp

theorem updateGt_3 [DecidableEq σ] {Z : σ → submoduleProjectiveVarieties} {z : σ → ℕ → ℝ} (h : R.LocMeasureCondition_2 Z z)
    (α : σ) (f : ℕ → (σ → ℤ) → ℤ) (hf : ∀ i, DependsOn (f i) {α}ᶜ)
    (hb : ∃ C : ℝ, R.BelowInProof (fun i ω => f i fun β => Z β i ω)
      fun i => C * Real.exp (z α i) / R.J i) :
    R.LocMeasureCondition_2 (Function.update Z α fun i ω => Z α i ω + f i fun β => Z β i ω) z ∧
      R.FilterLogCondition_2 Z (Function.update Z α fun i ω => Z α i ω + f i fun β => Z β i ω) := by
  let e : {β // β ≠ α} ↪ σ := ⟨Subtype.val, Subtype.val_injective⟩
  have hf' : ∀ i (x : σ → ℤ), (f i fun β => if β = α then 0 else x β) = f i x :=
    fun i x => hf i fun β hβ => by simp_all
  obtain ⟨hs, hn⟩ := addGt_9 (V := Z ∘ e) (h.addGtLog α) (fun β => h.1 (e β))
    (h.measureGtMono α e fun β => β.2) (fun i x => f i fun β => if hβ : β = α then 0 else x ⟨β, hβ⟩)
    (by simpa [e, hf'] using hb)
  have hc : R.LocMeasureCondition_2 (Function.update Z α fun i ω => Z α i ω + f i fun β => Z β i ω) z := by
    convert ((h.comp e).option hs hn).comp ⟨fun β => if hβ : β = α then none else some ⟨β, hβ⟩,
      fun β γ => by by_cases hβ : β = α <;> by_cases hγ : γ = α <;> simp_all⟩ using 1 <;>
      funext β <;> by_cases hβ : β = α <;> subst_vars <;> simp [*, e]
  exact ⟨hc, h.monoValueNonneg hc⟩

theorem measureFIdentityFIdentity {Z₁ Z₀ : submoduleProjectiveVarieties} {z} {V : τ → submoduleProjectiveVarieties} (l₁ : ∀ i, Loc (Z₁ i))
    (l₀ : ∀ i, Loc (Z₀ i)) (l : ∀ β i, Loc (V β i)) (hz : R.FilterLogCondition z) (u : ℕ → ℕ)
    (hu : ∀ᶠ i in (R.U : Filter ℕ), 1 ≤ u i ∧ R.J i * u i ≤ Real.exp (z i))
    (h : R.FilterRealCondition fun i => fderivEqAdd (productUniformMeasure.map fun ω => ((Z₁ i ω, Z₀ i ω), fun β => V β i ω))
      (((measureInProof_4 (z i - Real.log (u i))).prod
        (ProbabilityTheory.uniformOn (Set.Ico (0 : ℤ) (u i)))).prod (productUniformMeasure.map fun ω β => V β i ω))) :
    R.MeasureUniformOnCondition (coeffEqSupport u • Z₁ + Z₀) z ∧ R.ProdRealCondition (coeffEqSupport u • Z₁ + Z₀) V := by
  have l₂ : ∀ i, Loc fun ω => (Z₁ i ω, Z₀ i ω) := fun i => (l₁ i).evalEqZero (l₀ i)
  refine MeasureProdCondition.measureFIdentity (fIdentity_5 (FilterRealCondition.add h (expGt_6 (hu.mono fun i hi => hi.2)))
    (fun _ => valueNonneg_27 _ _) ?_) (fun i => (l₂ i).comp fun c => (u i : ℤ) * c.1 + c.2) l hz
  filter_upwards [hu] with i hi
  have := isProbabilityMeasureMeasure_2 (z i) hi.1
  exact (prodBound_5 (l₂ i) (ResidueGeometry.Loc.productSubmodules fun β => l β i) (measureInProof_10 (z i) (u i)) (measureInProof_4 (z i))
    fun c => (u i : ℤ) * c.1 + c.2).trans (add_le_add le_rfl (measureLeExp_3 (z i) hi.1))

theorem LocMeasureCondition_2.detNeAlgebraMap {Z : σ → submoduleProjectiveVarieties} {z} (h : R.LocMeasureCondition_2 Z z) : R.subfieldInProof_2 Z fun α => R.logHeightLeFinrank_2 (z α) := by
  intro Q h1 hE hQ
  have hα : ∀ α, R.FilterRealCondition fun i =>
      fderivEqAdd ((measureInProof_4 (z α i)).map fun x => x % (Q α i : ℤ)) (measureInProof_6 (Q α i)) := fun α => by
    rcases hQ α with e | e
    · exact zeroGt.congr' (Eventually.of_forall fun i => by
      simp only [e, Pi.one_apply, Nat.cast_one, measureIdentity_14, valueEqZero_39])
    · exact (expGt_6 (mulLeExp_5 (h.2.1 α) (h1 α) (hE α) e)).mono
        (fun _ => valueNonneg_27 _ _) fun i => measureLeExp _ (h1 α i)
  exact (h.2.2.add (FilterRealCondition.mprInProof hα)).mono (fun _ => valueNonneg_27 _ _) fun i =>
    (measureBound_2 (h.1 · i) _ (fun α => by exact_mod_cast h1 α i) _).trans
      (add_le_add le_rfl (measureBound _ _ (h1 · i)))

theorem subfieldInProof_2.comp {Z : σ → submoduleProjectiveVarieties} {t} (h : R.subfieldInProof_2 Z t) (l : ∀ α i, Loc (Z α i)) (e : τ ↪ σ) :
    R.subfieldInProof_2 (Z ∘ e) (t ∘ e) := by
  intro Q h1 hE hQ
  have ext : ∀ P : σ → (ℕ → ℕ) → Prop, (∀ b, P (e b) (Q b)) → (∀ α, P α 1) →
      ∀ α, P α (Function.extend e Q 1 α) := fun P hb h1 α => by
    classical
    rw [Function.extend_def]
    split_ifs with h
    · have := hb h.choose
      rwa [h.choose_spec] at this
    exact h1 α
  have h1Impl := ext (fun _ q => ∀ i, 1 ≤ q i) h1 fun _ _ => le_rfl
  refine (h _ h1Impl (ext (fun _ q => R.FilterExpCondition_2 (coeffEqSupport q)) hE fun _ => R.cGt 1)
    (ext (fun α q => q = 1 ∨ R.logHeightLeFinrank_2 (fun i => Real.log (q i)) < t α) hQ fun _ => Or.inl rfl)).mono
    (fun _ => valueNonneg_27 _ _) fun i => ?_
  have := fun α => isProbabilityMeasureMeasure (u := Function.extend e Q 1 α i) (by exact_mod_cast h1Impl α i)
  have h' := discreteMeasurableSpaceLe
    (ResidueGeometry.Loc.productSubmodules fun α => (l α i).comp (· % (Function.extend e Q 1 α i : ℤ)))
    (fun x b => x (e b)) (Measure.pi fun α => measureInProof_6 (Function.extend e Q 1 α i))
  rw [measureIdentity_11] at h'
  simpa only [e.injective.extend_apply, Function.comp_apply] using h'

private theorem addGt_114 {X Y W : submoduleProjectiveVarieties} {x y} (h : R.LocMeasureCondition_2 ![X, Y] ![x, y]) (hW : R.MeasureUniformOnCondition W x)
    (Q : ℕ → ℕ) (hQ : ∀ᶠ i in (R.U : Filter ℕ), 1 ≤ Q i ∧ R.J i * Q i ≤ Real.exp (x i))
    (hi : ∀ i, ProbabilityTheory.IndepFun (W i) (fun ω => (X i ω, fun _ : Unit => Y i ω)) productUniformMeasure) :
    R.LocMeasureCondition_2 ![coeffEqSupport Q • (fun i ω => W i ω / (Q i : ℤ)) + fun i ω => X i ω % (Q i : ℤ), Y]
      ![x, y] := by
  have hj : MeasureProdCondition R X x fun _ : Unit => Y :=
    fIdentityLocIff (h.addGtLog 0) (h.measureGtMono 0 (fun _ => 1) (by decide))
  have hd := expGt_6 (hQ.mono fun _ h => h.2)
  obtain ⟨h₁, h₂⟩ := measureFIdentityFIdentity (fun i => (hW.1 () i).comp (· / (Q i : ℤ)))
    (fun i => (h.1 0 i).comp (· % (Q i : ℤ))) (fun _ => h.1 1) (hW.2.1 ()) Q hQ
    (fIdentity_5 ((hW.measureGt.add hd).add (FilterRealCondition.add hj hd)) (fun _ => valueNonneg_27 _ _)
      (hQ.mono fun i hq =>
        prodLeMeasure (hW.1 () i) (h.1 0 i) (ResidueGeometry.Loc.productSubmodules fun _ => h.1 1 i) (x i) hq.1 (hi i)))
  exact optionFinCases_2 h₁ (h.addGtLog 1) h₂

theorem existsRealZMODCondition {X Y X₂ Y₂ : submoduleProjectiveVarieties} {x y} (h : R.LocMeasureCondition_2 ![X, Y] ![x, y])
    (h₂ : R.LocMeasureCondition_2 ![X₂, Y₂] ![x, y]) (Q : ℕ → ℕ)
    (hQ : ∀ᶠ i in (R.U : Filter ℕ), 1 ≤ Q i ∧ R.J i * Q i ≤ Real.exp (x i)) (hX : R.RealZMODCondition Q X X₂) :
    ∃ X₃, R.LocMeasureCondition_2 ![X₃, Y] ![x, y] ∧ R.LocMeasureCondition_2 ![X₃, Y₂] ![x, y] ∧ R.RealZMODCondition Q X X₃ ∧
      R.RealZMODCondition Q X₃ X₂ := by
  obtain ⟨W, hW, hi⟩ := indepFunGt (Z := Sum.elim ![X, Y] ![X₂, Y₂])
    (fun | .inl a => h.1 a | .inr a => h₂.1 a) (h.2.1 0)
  have c₁ := addGt_114 h hW Q hQ fun i => (hi i).comp (φ := id)
    (ψ := fun v : Fin 2 ⊕ Fin 2 → ℤ => (v (.inl 0), fun _ : Unit => v (.inl 1)))
    measurable_id Measurable.of_discrete
  have c₂ := addGt_114 h₂ hW Q hQ fun i => (hi i).comp (φ := id)
    (ψ := fun v : Fin 2 ⊕ Fin 2 → ℤ => (v (.inr 0), fun _ : Unit => v (.inr 1)))
    measurable_id Measurable.of_discrete
  have e : ∀ i ω, X i ω ≡ (coeffEqSupport Q • (fun i ω => W i ω / (Q i : ℤ)) + fun i ω => X i ω % (Q i : ℤ))
      i ω [ZMOD Q i] := fun i ω => by simp [Int.ModEq]
  refine ⟨_, c₁, c₂.monoValueNonneg_2 ?l (monoValueNonneg_3 c₂.1 ?l fun α => ?_),
    FilterRealCondition.mono hX (fun _ => measureReal_nonneg) fun i =>
      measureReal_mono fun ω hω => (hω (e i ω)).elim,
    FilterRealCondition.mono hX (fun _ => measureReal_nonneg) fun i =>
      measureReal_mono fun ω hω h' => hω ((e i ω).symm.trans h')⟩
  · intro α; fin_cases α; exacts [c₁.1 0, h₂.1 1]
  fin_cases α
  exacts [FilterRealCondition.mono hX (fun _ => measureReal_nonneg) fun i =>
    measureReal_mono fun ω hω h' => hω (by simp [h'.eq]), RealCondition_2.reflImpl _]

section SubmoduleCondition_2
variable [DecidableEq σ] [DecidableEq τ]
theorem zModLePow {Z : σ → submoduleProjectiveVarieties} (l : ∀ α i, Loc (Z α i)) (h : R.MeasureUniformOnCondition_2 Z) :
    ∃ E, R.FilterPrimesPrimesCondition Z E := by
  choose E hE using fun p : ℕ × Nat.Primes =>
    zModLeMeasure (q := (p.2 : ℕ) ^ R.n) fun α => l α p.1
  exact ⟨E, Eventually.of_forall fun p => (hE p).1, fIdentity_5 (primesIff.1 h)
    (fun _ => valueNonneg_6 _) (Eventually.of_forall fun p => (hE p).2)⟩

theorem FilterPrimesPrimesCondition.primesIffFIdentity {Z : σ → submoduleProjectiveVarieties} {E} (h : R.FilterPrimesPrimesCondition Z E) (l : ∀ α i, Loc (Z α i)) :
    R.MeasureUniformOnCondition_2 Z :=
  primesIff.2 (fIdentity_5 h.2 (fun _ => valueNonneg_27 _ _)
    (h.1.mono fun p hp => measureNeZMod (fun α => l α p.1) hp))

theorem FilterPrimesPrimesCondition.comp {Z : σ → submoduleProjectiveVarieties} {E} (h : R.FilterPrimesPrimesCondition Z E) (e : τ ↪ σ) :
    R.FilterPrimesPrimesCondition (Z ∘ e) fun p => E p ∘ e :=
  fIdentityValueNonnegGt h (fun _ => AddMonoidHom.mk' (· ∘ e) fun _ _ => rfl)
    (Eventually.of_forall fun _ => e.injective.surjective_comp_right) fun _ _ => rfl

theorem FilterPrimesPrimesCondition.smul {Z : σ → submoduleProjectiveVarieties} {E} (h : R.FilterPrimesPrimesCondition Z E) (l : ∀ α i, Loc (Z α i)) (g : ProjectiveVarietiesImpl) :
    R.FilterPrimesPrimesCondition (fun α => g • Z α) fun p α => moveVar (g p.1) (E p α) := by
  refine ⟨h.1.mono fun p hp => hp.locInProof (g p.1), h.2.congr' ?_ EventuallyEq.rfl⟩
  filter_upwards [h.1] with p hp
  exact (ResidueGeometry.locIdentity_2 (g p.1) ((hp.1.evalEqZero (ResidueGeometry.Loc.productSubmodules fun α => l α p.1)).comp
    fun c => ∃ α, c.1 α ≠ (c.2 α : ZMod _))).symm

theorem FilterPrimesPrimesCondition.fIdentityIsBigO {Z Z' : σ → submoduleProjectiveVarieties} {E} (h : R.FilterPrimesPrimesCondition Z E) (e : ∀ α, R.RealCondition_2 (Z α) (Z' α)) :
    R.FilterPrimesPrimesCondition Z' E := by
  refine ⟨h.1, fIdentity_5 (h.2.add ((FilterRealCondition.mprInProof e).comp_tendsto R.tendstoFilterPrimes)) (fun _ => valueNonneg_6 _)
    (Eventually.of_forall fun p => le_trans ?_ ((measureReal_union_le _ _).trans
      (add_le_add le_rfl (measureReal_iUnion_fintype_le _))))⟩
  refine measureReal_mono fun ω ⟨α, hα⟩ => ?_
  by_cases hz : Z α p.1 ω = Z' α p.1 ω
  · exact Or.inl ⟨α, hz ▸ hα⟩
  · exact Or.inr (Set.mem_iUnion.2 ⟨α, hz⟩)

theorem FilterPrimesPrimesCondition.mvPolynomialDvdAeval {Z : σ → submoduleProjectiveVarieties} {E} (h : R.FilterPrimesPrimesCondition Z E) {α γ : σ} (hNeInProof : α ≠ γ) {β χ : uniformOnInProof}
    (hβ : R.FilterExpCondition_2 β) (h0 : ∀ᶠ i in (R.U : Filter ℕ), β i ≠ 0) :
    R.FilterPrimesPrimesCondition (Function.update Z α (β • Z α + χ • Z γ)) fun p =>
      Function.update (E p) α fun ω => (β p.1 : ZMod _) * E p α ω + (χ p.1 : ZMod _) * E p γ ω := by
  have e := fIdentityValueNonnegGt (Z' := Function.update Z α (β • Z α + χ • Z γ)) h
    (fun p => polynomialInProof_8 α γ (β p.1 : ZMod ((p.2 : ℕ) ^ R.n)) (χ p.1))
    ((filterPrimesIsUnit hβ h0).mono fun p hp => surjectivePolynomial hNeInProof hp _) fun p ω => by
      funext δ; by_cases hδ : δ = α <;> simp [polynomialInProof_8, hδ]
  convert e using 2 with p
  funext δ ω
  by_cases hδ : δ = α <;> simp [polynomialInProof_8, hδ]

end SubmoduleCondition_2

theorem LocMeasureCondition_2.cardCompTendsto {Z : σ → submoduleProjectiveVarieties} {z : σ → ℕ → ℝ} (h : R.LocMeasureCondition_2 Z z) : R.MeasureUniformOnCondition_2 Z := by
  refine primesIff.2 (fIdentity_5 ((h.2.2.add (FilterRealCondition.mprInProof fun (_ : σ) => mulOneDivIsBigOReflGt 2)).comp_tendsto
    R.tendstoFilterPrimes) (fun _ => valueNonneg_27 _ _) ?_)
  filter_upwards [powLeExp_9, R.tendstoFilterPrimes.eventually valuePos_18,
    eventually_all.2 fun α => R.tendstoFilterPrimes.eventually (h.2.1 α).1] with p hq hJImpl hz
  have h1 : 1 ≤ (p.2 : ℕ) ^ R.n := Nat.one_le_pow _ _ p.2.2.pos
  refine (measureBound_2 (h.1 · p.1) _ (fun _ => by exact_mod_cast h1) _).trans (add_le_add le_rfl
    ((measureBound (z · p.1) _ fun _ => h1).trans (Finset.sum_le_sum fun α _ =>
      (measureLeExp _ h1).trans ((div_le_div_iff₀ (Real.exp_pos _) hJImpl).2 ?_))))
  nlinarith [hq.trans (Real.exp_le_exp.2 (hz α))]

theorem MeasureUniformOnCondition_2.comp {Z : σ → submoduleProjectiveVarieties} (h : R.MeasureUniformOnCondition_2 Z) (l : ∀ α i, Loc (Z α i)) (e : τ ↪ σ) :
    R.MeasureUniformOnCondition_2 (Z ∘ e) := by
  refine fIdentity_5 h (fun _ => valueNonneg_27 _ _) ?_
  filter_upwards [primeInProof_13] with p hp
  have := isProbabilityMeasureMeasure (u := (p.2 : ℤ) ^ R.n) (one_le_pow₀ (by exact_mod_cast hp.one_lt.le))
  have h' := discreteMeasurableSpaceLe (ResidueGeometry.Loc.productSubmodules fun α => (l α p.1).comp (· % (p.2 : ℤ) ^ R.n))
    (fun x b => x (e b)) (Measure.pi fun _ => measureInProof_6 ((p.2 : ℤ) ^ R.n))
  rwa [measureIdentity_11] at h'

theorem MeasureUniformOnCondition_2.monoValueNonneg_2 {Z Z' : σ → submoduleProjectiveVarieties} (h : R.MeasureUniformOnCondition_2 Z) (l : ∀ α i, Loc (Z α i))
    (l' : ∀ α i, Loc (Z' α i)) (hl : R.FilterLogCondition_2 Z Z') : R.MeasureUniformOnCondition_2 Z' := by
  refine fIdentity_5 ((IsBigO.comp_tendsto hl.symm R.tendstoFilter_4).add h) (fun _ => valueNonneg_27 _ _) ?_
  filter_upwards [primeInProof_13] with p hp
  have := isProbabilityMeasureMeasure (u := (p.2 : ℤ) ^ R.n) (one_le_pow₀ (by exact_mod_cast hp.one_lt.le))
  have h' := discreteMeasurableSpaceLe (ResidueGeometry.Loc.productSubmodules (l' · p.1)) (fun x α => x α % (p.2 : ℤ) ^ R.n)
    (productUniformMeasure.map fun ω α => Z α p.1 ω)
  rw [measureMapMapGt (ResidueGeometry.Loc.productSubmodules (l · p.1))] at h'
  exact (addBound_17 _ _ _).trans (add_le_add h' le_rfl)

theorem MeasureUniformOnCondition_2.mvPolynomialDvdAeval [DecidableEq σ] {Z : σ → submoduleProjectiveVarieties} (h : R.MeasureUniformOnCondition_2 Z) (l : ∀ α i, Loc (Z α i))
    {α γ : σ} (hNeInProof : α ≠ γ) {β χ : uniformOnInProof} (hβ : R.FilterExpCondition_2 β) (h0 : ∀ᶠ i in (R.U : Filter ℕ), β i ≠ 0) :
    R.MeasureUniformOnCondition_2 (Function.update Z α (β • Z α + χ • Z γ)) := by
  obtain ⟨E, hE⟩ := zModLePow l h
  refine (hE.mvPolynomialDvdAeval hNeInProof hβ h0).primesIffFIdentity fun δ i => ?_
  by_cases hδ : δ = α
  · rw [hδ, Function.update_self]
    exact ((l α i).evalEqZero (l γ i)).comp fun c => β i * c.1 + χ i * c.2
  · rw [Function.update_of_ne hδ]
    exact l δ i

end UltrafilterFilterAtTopUniformOnData

end ArithmeticProofFramework.Ultralimits
