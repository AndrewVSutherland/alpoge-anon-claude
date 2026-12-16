module
public import P.Framework.DyadicCycleBound.SumProductFormulas.CenterInvariant

@[expose] public section

namespace ArithmeticProofFramework.DyadicCycleBound
open Finset hPowIdentity_7 Classical
open MulUnusedSectionVarsTheory (zMod)
open W (F)
open Comp (CompCondition normedFieldEqNorm valuationLeOne kIdentity powStrictBound injectiveInProof sumIdentity)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section

lemma iffStatementEqProofTypeNeNoneIff {J N T V : Type} (nm : J → Option N) (natDegreeEqQ : J → Prop) (cd : N → T) (hcd : cd.Injective)
    {ac : J → Prop} {toPArithmeticAction : J → F} {tg : J → T} {polynomialMvPolynomial_3 : J → V} (val : N → V)
    (hac : ∀ i, ac i ↔ nm i ≠ none) (hro : ∀ i n, nm i = some n → toPArithmeticAction i = adjoinEqTop (natDegreeEqQ i))
    (eqnCutSubIff : ∀ i n, nm i = some n → tg i = cd n)
    (huniq : ∀ i k n, nm i = some n → nm k = some n → (natDegreeEqQ i ↔ natDegreeEqQ k) → i = k)
    (hex : ∀ i n, nm i = some n → ∃ k, nm k = some n ∧ (natDegreeEqQ k ↔ ¬ natDegreeEqQ i))
    (hvalImpl : ∀ i n, nm i = some n → ¬ natDegreeEqQ i → polynomialMvPolynomial_3 i = val n) :
    InlIdentityInlCondition ac toPArithmeticAction tg polynomialMvPolynomial_3 ↔ ∀ i n, nm i = some n → natDegreeEqQ i → polynomialMvPolynomial_3 i = val n := by
  have hSomeInj : ∀ i k n m, nm i = some n → nm k = some m → (tg i = tg k ↔ n = m) := fun i k n m hi hk => by
    rw [eqnCutSubIff i n hi, eqnCutSubIff k m hk, hcd.eq_iff]
  constructor
  · intro h i n hi hl
    obtain ⟨j, hj, ht, hr, hvImpl, -⟩ := h i ((hac i).2 (by simp [hi]))
    obtain ⟨m, hm⟩ := Option.ne_none_iff_exists'.1 ((hac j).1 hj)
    obtain rfl := (hSomeInj i j n m hi hm).1 ht
    rw [hvImpl, hvalImpl j n hm]
    intro hlj
    exact hr (by rw [hro i n hi, hro j n hm, oneIdentity_2 hl, oneIdentity_2 hlj])
  · intro h i hi
    obtain ⟨n, hn⟩ := Option.ne_none_iff_exists'.1 ((hac i).1 hi)
    have hvImpl : ∀ k, nm k = some n → polynomialMvPolynomial_3 k = val n := fun k hk => by
      by_cases hl : natDegreeEqQ k
      · exact h k n hk hl
      · exact hvalImpl k n hk hl
    obtain ⟨j, hj, hlj⟩ := hex i n hn
    refine ⟨j, (hac j).2 (by simp [hj]), (hSomeInj i j n n hn hj).2 rfl, ?_, by rw [hvImpl i hn, hvImpl j hj], ?_⟩
    · rw [hro i n hn, hro j n hj]
      by_cases hl : natDegreeEqQ i
      · rw [oneIdentity_2 hl, valueEqZero_9 (fun h' => hlj.1 h' hl)]; exact one_ne_zero
      · rw [valueEqZero_9 hl, oneIdentity_2 (hlj.2 hl)]; exact zero_ne_one
    · intro k hk ht
      obtain ⟨m, hm⟩ := Option.ne_none_iff_exists'.1 ((hac k).1 hk)
      obtain rfl := (hSomeInj i k n m hn hm).1 ht
      by_cases e : natDegreeEqQ k ↔ natDegreeEqQ i
      · exact .inl (huniq k i n hm hn e)
      · exact .inr (huniq k j n hm hj (by tauto))

lemma trueAndEqIffGt {J P : Type} [Fintype J] {ν : J → P} (hν : ν.Injective) (v : J → F) (j : J) :
    existsMatrixFull (fun _ => 1) ν v (ν j) = v j := by
  simp [existsMatrixFull, hν.eq_iff, sumIdentity_4]

lemma MatrixSubmoduleSrcData.injectiveInProof_28 (𝓛 : MatrixSubmoduleSrcData) : 𝓛.encodeBound_2.Injective := by
  intro n m h
  have h1 : n.1 = m.1 := funext fun t => congrFun h (.inl t)
  have h2 : 𝓛.cn n.2 = 𝓛.cn m.2 := funext fun t => congrFun h (.inr t)
  exact Prod.ext h1 (𝓛.cn.injective h2)

namespace ShapeKindData
variable {𝓛 : MatrixSubmoduleSrcData} {p : ShapeKindData 𝓛}

lemma srcIff_2 (hp : p.SubringLamCondition) {n : 𝓛.matrixInProof_2} {c : Fin (𝓛.H + 1)} :
    p.matrixSubmoduleSubmodule n = some c ↔ ∃ g k s, p.src (g, c, k) s = some n := by
  unfold matrixSubmoduleSubmodule
  constructor
  · split_ifs with h
    · intro e
      obtain rfl := Option.some_inj.1 e
      exact ⟨_, _, _, h.choose_spec⟩
    · simp
  · rintro ⟨g, k, s, hs⟩
    have h : ∃ s : 𝓛.matrixSubmodule_2 × 𝓛.submoduleInProof_25, p.src s.1 s.2 = some n := ⟨((g, c, k), s), hs⟩
    simp only [h, ↓reduceDIte, (hp.1 n _ _ _ _ h.choose_spec hs).1]

lemma centerInvariantIffInl (hp : p.SubringLamCondition) (hb : 𝓛.H + 1 ≤ 2 ^ 𝓛.b) (o : zMod 𝓛.T × 𝓛.matrixSubmodule) (c : Fin (𝓛.H + 1)) :
    normedFieldEqNorm (p.centerInvariant o) = c ↔ p.matrixSubmoduleSubmodule (o.1, .inl o.2) = some c := by
  obtain ⟨d, hd⟩ := Option.ne_none_iff_exists'.1 (hp.2.1 o.1 o.2)
  simp only [centerInvariant, hd, Option.elim]
  rw [kIdentity (lt_of_lt_of_le d.2 hb), Fin.val_inj, Option.some_inj]

structure InjCenterInvariantInjectiveIsLeft (p : ShapeKindData 𝓛) : Prop where
  inj : (𝓛.ψ p.centerInvariant).Injective
  cell : ∀ o g q, 𝓛.ψ p.centerInvariant o = (g, .inl q) → p.matrixSubmoduleSubmodule (o.1, .inl o.2) = some q.1

lemma centerInvariantNeNoneIffExists (hp : p.SubringLamCondition) (hψ : 𝓛.InjectiveInlCondition) (hb : 𝓛.H + 1 ≤ 2 ^ 𝓛.b) : p.InjCenterInvariantInjectiveIsLeft := by
  have h := hψ p.centerInvariant (fun γ => by
      convert hp.2.2.2.2 γ using 2
      ext o
      simp [centerInvariantIffInl hp hb])
    fun o => by
      obtain ⟨d, hd⟩ := Option.ne_none_iff_exists'.1 (hp.2.1 o.1 o.2)
      rw [(centerInvariantIffInl hp hb o d).2 hd]
      exact d.2
  exact ⟨h.1, fun o g q hq => (centerInvariantIffInl hp hb o q.1).1 (h.2 o g q hq)⟩

variable {c : Fin (𝓛.H + 1)} {g : zMod 𝓛.T} {n : 𝓛.matrixInProof_2}

lemma inlEqSrc {s : 𝓛.TwoNegCondition × 𝓛.submoduleInProof_25} : p.submoduleInProof_110 c g (.inl s) = p.src (g, c, s.1) s.2 := rfl

lemma inrIffCenterInvariant_2 (hψ : p.InjCenterInvariantInjectiveIsLeft) {q : Fin 𝓛.π} : p.submoduleInProof_110 c g (.inr (.inl q)) = some n ↔
    ∃ o, 𝓛.ψ p.centerInvariant o = (g, .inl (c, q)) ∧ (o.1, .inl o.2) = n := by
  simp only [submoduleInProof_110, Sum.elim_inr, Sum.elim_inl]
  split_ifs with h
  · rw [Option.some_inj]
    constructor
    · rintro rfl
      exact ⟨_, h.choose_spec, rfl⟩
    · rintro ⟨o, ho, rfl⟩
      rw [hψ.inj (h.choose_spec.trans ho.symm)]
  · simp only [false_iff]
    rintro ⟨o, ho, -⟩
    exact h ⟨o, ho⟩

lemma inrIffCenterInvariant (hψ : p.InjCenterInvariantInjectiveIsLeft) {r : Fin 𝓛.ratFuncSubmodule} : p.submoduleInProof_110 c g (.inr (.inr (.inl r))) = some n ↔
    ∃ o, 𝓛.ψ p.centerInvariant o = (g, .inr r) ∧ p.matrixSubmoduleSubmodule (o.1, .inl o.2) = some c ∧ (o.1, .inl o.2) = n := by
  simp only [submoduleInProof_110, Sum.elim_inr, Sum.elim_inl]
  split_ifs with h
  · rw [Option.some_inj]
    constructor
    · rintro rfl
      exact ⟨_, h.choose_spec.1, h.choose_spec.2, rfl⟩
    · rintro ⟨o, ho, -, rfl⟩
      rw [hψ.inj (h.choose_spec.1.trans ho.symm)]
  · simp only [false_iff]
    rintro ⟨o, ho, hc, -⟩
    exact h ⟨o, ho, hc⟩

lemma inrIff_5 {u : Fin 𝓛.SubmoduleMatrixCondition × Bool ⊕ Fin 𝓛.matrixInProof_10} : p.submoduleInProof_110 c g (.inr (.inr (.inr u))) = some n ↔
    p.matrixSubmoduleSubmodule (g, .inr u) = some c ∧ (g, .inr u) = n := by
  simp only [submoduleInProof_110, Sum.elim_inr]
  split_ifs with h <;> simp [h]

def elimCenterInvariant (p : ShapeKindData 𝓛) (n : 𝓛.matrixInProof_2) : zMod 𝓛.T × 𝓛.ValuationSubringValuationCondition :=
  n.2.elim (fun q => ((𝓛.ψ p.centerInvariant (n.1, q)).1, .inr ((𝓛.ψ p.centerInvariant (n.1, q)).2.map Prod.snd .inl)))
    fun u => (n.1, .inr (.inr (.inr u)))

lemma notIsLeft : ¬ (p.elimCenterInvariant n).2.isLeft := by
  obtain ⟨g, q | u⟩ := n <;> simp [elimCenterInvariant]

lemma iffCell (hψ : p.InjCenterInvariantInjectiveIsLeft) {i : zMod 𝓛.T × 𝓛.ValuationSubringValuationCondition} (hi : ¬ i.2.isLeft) :
    p.submoduleInProof_110 c i.1 i.2 = some n ↔ i = p.elimCenterInvariant n ∧ p.matrixSubmoduleSubmodule n = some c := by
  constructor
  · obtain ⟨g, _ | q | r | u⟩ := i
    · simp at hi
    · rw [inrIffCenterInvariant_2 hψ]
      rintro ⟨o, ho, rfl⟩
      exact ⟨by simp [elimCenterInvariant, ho], hψ.cell o g (c, q) ho⟩
    · rw [inrIffCenterInvariant hψ]
      rintro ⟨o, ho, hc, rfl⟩
      exact ⟨by simp [elimCenterInvariant, ho], hc⟩
    · rw [inrIff_5]
      rintro ⟨hc, rfl⟩
      exact ⟨rfl, hc⟩
  · rintro ⟨rfl, hc⟩
    obtain ⟨g, w | u⟩ := n
    · rcases hk : 𝓛.ψ p.centerInvariant (g, w) with ⟨g', ⟨d, q⟩ | r⟩
      · obtain rfl : d = c := Option.some_inj.1 ((hψ.cell _ _ _ hk).symm.trans hc)
        simp only [elimCenterInvariant, Sum.elim_inl, hk, Sum.map_inl]
        exact (inrIffCenterInvariant_2 hψ).2 ⟨(g, w), hk, rfl⟩
      · simp only [elimCenterInvariant, Sum.elim_inl, hk, Sum.map_inr]
        exact (inrIffCenterInvariant hψ).2 ⟨(g, w), hk, hc, rfl⟩
    · exact inrIff_5.2 ⟨hc, rfl⟩

lemma iEqK (hp : p.SubringLamCondition) (hψ : p.InjCenterInvariantInjectiveIsLeft) (i k : zMod 𝓛.T × 𝓛.ValuationSubringValuationCondition) (hi : p.submoduleInProof_110 c i.1 i.2 = some n)
    (hk : p.submoduleInProof_110 c k.1 k.2 = some n) (e : i.2.isLeft ↔ k.2.isLeft) : i = k := by
  by_cases h : i.2.isLeft
  · obtain ⟨g, s | _⟩ := i
    · obtain ⟨g', s' | _⟩ := k
      · obtain ⟨h1, h2⟩ := hp.1 n _ _ _ _ hi hk
        have hg : g = g' := congrArg Prod.fst h1
        have hs : s = s' := Prod.ext (congrArg (fun x => x.2.2) h1) h2
        subst hg hs
        rfl
      · simp at e
    · simp at h
  · rw [((iffCell hψ h).1 hi).1, ((iffCell hψ ((not_congr e).1 h)).1 hk).1]

lemma isLeftIdentity_2 (hp : p.SubringLamCondition) (hψ : p.InjCenterInvariantInjectiveIsLeft) (i : zMod 𝓛.T × 𝓛.ValuationSubringValuationCondition) (hi : p.submoduleInProof_110 c i.1 i.2 = some n) :
    ∃ k : zMod 𝓛.T × 𝓛.ValuationSubringValuationCondition, p.submoduleInProof_110 c k.1 k.2 = some n ∧ (k.2.isLeft ↔ ¬ i.2.isLeft) := by
  by_cases h : i.2.isLeft
  · obtain ⟨g, s | _⟩ := i
    · have hc := (srcIff_2 hp).2 ⟨g, s.1, s.2, hi⟩
      exact ⟨p.elimCenterInvariant n, (iffCell hψ notIsLeft).2 ⟨rfl, hc⟩, by simp [notIsLeft]⟩
    · simp at h
  · obtain ⟨g, k, s, hs⟩ := (srcIff_2 hp).1 ((iffCell hψ h).1 hi).2
    exact ⟨(g, .inl (k, s)), hs, by simp [h]⟩
end ShapeKindData

end
end ArithmeticProofFramework.DyadicCycleBound
