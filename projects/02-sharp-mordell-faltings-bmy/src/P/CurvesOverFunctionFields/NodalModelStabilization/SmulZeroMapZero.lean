import P.CurvesOverFunctionFields.NodalModelStabilization.PlaceInlInr
import P.CurvesOverFunctionFields.LocalNodalReduction.RedHa

noncomputable section

namespace Arithmetic.FunctionFieldCurves.SkelParTheory

open scoped Classical

theorem sumIdentity_780 {α : Type} {P Q : α → Prop} (h : ∀ x, P x ↔ Q x) (f : α → ℤ) :
    ∑ᶠ (x) (_ : P x), f x = ∑ᶠ (x) (_ : Q x), f x := by
  have : P = Q := funext fun x => propext (h x)
  rw [this]

theorem smulZeroMapZero : GroundCondition_32 := by
  intro G K hCS L Ω F _ _ _ _ _ _ t hB X b S M hM E c C I sp p hE argumentInProof_3 enumInProof
  intro β' a e e' h1 h2
  have ha0 : a ≠ 0 := by
    rintro rfl
    rw [smul_zero, map_zero] at h1
    exact zero_ne_one h1
  have hg : ∀ i f, ∃ d, M.v i f = b.1 d := fun i => ((K.localInProof_2 L Ω F t hB X b).2 S M.toValuationRedRedData hM.toValuationAlgebraMapInjRedData i).2.1
  have sc : ∀ i, ∃ d : Ω, M.v i (d • a) = 1 := fun i => by
    obtain ⟨d, -, hd⟩ := hM.toValuationAlgebraMapInjRedData.genEqAlgebraMap (hg i) ha0
    exact ⟨d, hd⟩
  have hsym : ∀ x (β'' : Σ i, PlaceImpl L (S.inlInr_54 C i)),
      (M.isIntegralAdjoin I sp p).Over x β'' ↔ (M.isIntegralAdjoin I sp p).Over x (I.topInProof β'') := by
    intro x β''
    constructor
    · rintro (h | h)
      · exact Or.inr (h.trans (I.hTopIdentity β'').symm)
      · exact Or.inl h
    · rintro (h | h)
      · exact Or.inr h
      · exact Or.inl (h.trans (I.hTopIdentity β''))
  have hRangeBoundIdentity_2 : ∀ β : S.endInProof, S.topInProof β ∈ S.rangeBound → β ∈ S.rangeBound := fun β hb =>
    (rangeBoundIffTop_2 S β).2 (fun h3 => ((rangeBoundIffTop_2 S _).1 hb) (by rw [S.hTopIdentity, h3]))
  rcases enumInProof.cases β' with ⟨β, rfl⟩ | ⟨e0, l, rfl⟩
  · by_cases h : β ∈ E
    ·
      let e0 : E := ⟨β, h⟩
      have hk : I.topInProof (S.toLexIdentity C β) = S.placeInlInr C e0 none := I.head e0
      have hs : ∀ x, (M.isIntegralAdjoin I sp p).Over x (S.toLexIdentity C β) ↔ M.Over x β ∧ (C e0).τ x = none :=
        fun x => (hsym x _).trans (by rw [hk]; exact enumInProof.cut e0 none x)
      have hm : (C e0).m (e' • a) = 1 := by
        have h3 : (M.isIntegralAdjoin I sp p).v (I.topInProof (S.toLexIdentity C β)).1 (e' • a) = 1 := h2
        rw [hk] at h3
        exact h3
      obtain ⟨d, hd⟩ := sc (S.topInProof β).1
      have := hCS L Ω F t hB X b S M hM β (hE β h).1 (c β) (C e0) (argumentInProof_3 e0) none a e' e d hm h1 hd
      have key : I.topPos.topInProof (S.toLexIdentity C β) = S.placeInlInr C e0 none := hk
      rw [key, sumIdentity_780 hs]
      split_ifs with hc
      swap
      · exact absurd ((enumInProof.nodes.1 β).2 (hE β h).1) hc
      rw [this, if_pos rfl, if_neg (by simp), add_zero, add_comm]
      rfl
    · by_cases h' : S.topInProof β ∈ E
      ·
        let e0 : E := ⟨S.topInProof β, h'⟩
        have hk : I.topInProof (S.toLexIdentity C β) = S.placeInlInr C e0 (some 0) := by
          have t := I.tail e0
          simp only [e0, S.hTopIdentity] at t
          exact t
        have hs : ∀ x, (M.isIntegralAdjoin I sp p).Over x (S.toLexIdentity C β) ↔ M.Over x (S.topInProof β) ∧ (C e0).τ x = some 0 :=
          fun x => (hsym x _).trans (by rw [hk]; exact enumInProof.cut e0 (some 0) x)
        have hm : (C e0).m (e' • a) = 1 := by
          have h3 : (M.isIntegralAdjoin I sp p).v (I.topInProof (S.toLexIdentity C β)).1 (e' • a) = 1 := h2
          rw [hk] at h3
          exact h3
        obtain ⟨d, hd⟩ := sc (S.topInProof β).1
        have h1Impl : M.v (S.topInProof (S.topInProof β)).1 (e • a) = 1 := by rw [S.hTopIdentity]; exact h1
        have := hCS L Ω F t hB X b S M hM (S.topInProof β) (hE _ h').1 (c (S.topInProof β)) (C e0) (argumentInProof_3 e0) (some 0) a e' d e
          hm hd h1Impl
        have key : I.topPos.topInProof (S.toLexIdentity C β) = S.placeInlInr C e0 (some 0) := hk
        rw [key, sumIdentity_780 hs]
        split_ifs with hc
        swap
        · exact absurd ((enumInProof.nodes.1 β).2 (hRangeBoundIdentity_2 β (hE _ h').1)) hc
        rw [this, if_neg (by simp), if_pos rfl, S.hTopIdentity, add_zero, add_comm]
        rfl
      ·
        have hk := I.keep β h h'
        have h2' : M.v (S.topInProof β).1 (e' • a) = 1 := by
          have h3 : (M.isIntegralAdjoin I sp p).v (I.topInProof (S.toLexIdentity C β)).1 (e' • a) = 1 := h2
          rw [hk] at h3
          exact h3
        have := hM.slope β a e e' h1 h2'
        have key : I.topPos.topInProof (S.toLexIdentity C β) = S.toLexIdentity C (S.topInProof β) := hk
        rw [key, sumIdentity_780 (enumInProof.keep β h h')]
        split_ifs with hc
        · rw [if_pos ((enumInProof.nodes.1 β).1 hc)] at this
          exact this
        · rw [if_neg (fun h3 => hc ((enumInProof.nodes.1 β).2 h3))] at this
          exact this
  ·
    rw [sumIdentity_780 (enumInProof.cut e0 l)]
    rcases l with _ | l'
    · have hk : I.topInProof (S.placeInlInr C e0 none) = S.toLexIdentity C e0.1 := by rw [← I.head e0, I.hTopIdentity]
      have h2' : M.v e0.1.1 (e' • a) = 1 := by
        have h3 : (M.isIntegralAdjoin I sp p).v (I.topInProof (S.placeInlInr C e0 none)).1 (e' • a) = 1 := h2
        rw [hk] at h3
        exact h3
      obtain ⟨d, hd⟩ := sc (S.topInProof e0.1).1
      have := hCS L Ω F t hB X b S M hM e0.1 (hE _ e0.2).1 (c             e0.1) (C e0) (argumentInProof_3 e0) none a e e' d h1 h2' hd
      have key : I.topPos.topInProof (S.placeInlInr C e0 none) = S.toLexIdentity C e0.1 := hk
      rw [key]
      split_ifs with hc
      swap
      · exact absurd ((enumInProof.nodes.2 e0 none).2 (Or.inl rfl)) hc
      rw [this, if_pos rfl, if_neg (by simp), add_zero]
      rfl
    · by_cases hl : l' = 0
      · subst hl
        have hk : I.topInProof (S.placeInlInr C e0 (some 0)) = S.toLexIdentity C (S.topInProof e0.1) := by rw [← I.tail e0, I.hTopIdentity]
        have h2' : M.v (S.topInProof e0.1).1 (e' • a) = 1 := by
          have h3 : (M.isIntegralAdjoin I sp p).v (I.topInProof (S.placeInlInr C e0 (some 0))).1 (e' • a) = 1 := h2
          rw [hk] at h3
          exact h3
        obtain ⟨d, hd⟩ := sc e0.1.1
        have := hCS L Ω F t hB X b S M hM e0.1 (hE _ e0.2).1 (c e0.1) (C e0) (argumentInProof_3 e0) (some 0) a e d e' h1 hd h2'
        have key : I.topPos.topInProof (S.placeInlInr C e0 (some 0)) = S.toLexIdentity C (S.topInProof e0.1) := hk
        rw [key]
        split_ifs with hc
        swap
        · exact absurd ((enumInProof.nodes.2 e0 (some 0)).2 (Or.inr rfl)) hc
        rw [this, if_neg (by simp), if_pos rfl, add_zero]
        rfl
      · have hnn : S.placeInlInr C e0 (some l') ∉ I.topPos.rangeBound := fun hn => by
          rcases (enumInProof.nodes.2 e0 (some l')).1 hn with h3 | h3 <;> simp_all
        obtain ⟨d, hd⟩ := sc e0.1.1
        obtain ⟨d', hd'⟩ := sc (S.topInProof e0.1).1
        have := hCS L Ω F t hB X b S M hM e0.1 (hE _ e0.2).1 (c e0.1) (C e0) (argumentInProof_3 e0) (some l') a e d d' h1 hd hd'
        split_ifs with hc
        · exact absurd hc hnn
        rw [this, if_neg (by simp), if_neg (by simpa using hl)]
        simp only [add_zero]
        rfl

end Arithmetic.FunctionFieldCurves.SkelParTheory
