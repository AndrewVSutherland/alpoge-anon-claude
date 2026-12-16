module

public import P.DiophantineApplications.PowerFreeValueDensities.PowerFreeShortIntervalBound

@[expose] public section

namespace Corollaries.PowerFreeValues

variable {α : Type} [Primcodable α]

private theorem primrecGtPow : Primrec₂ fun a n : ℕ => a ^ n := by
  refine (Primrec.nat_rec (Primrec.const 1)
    (Primrec.nat_mul.comp (Primrec.snd.comp Primrec.snd) Primrec.fst).to₂).of_eq ?_
  intro a n
  induction n with
  | zero => rfl
  | succ n ih => simp [pow_succ, ih]

private theorem computableGt_6 {f g : α → ℕ} (hf : Computable f) (hg : Computable g) :
    Computable fun a => f a + g a :=
  Primrec.nat_add.to_comp.comp hf hg

private theorem computableGt_5 {f g : α → ℕ} (hf : Computable f) (hg : Computable g) :
    Computable fun a => f a * g a :=
  Primrec.nat_mul.to_comp.comp hf hg

private theorem computableGt_7 {f g : α → ℕ} (hf : Computable f) (hg : Computable g) :
    Computable fun a => f a ^ g a :=
  primrecGtPow.to_comp.comp hf hg

private theorem computableGtAdd_3 {f : α → ℕ} (hf : Computable f) (c e : ℕ) :
    Computable fun a => c * f a + e :=
  computableGt_6 (computableGt_5 (Computable.const c) hf) (Computable.const e)

private theorem computableGt_267 {d H : α → ℕ} (hd : Computable d) (hH : Computable H) :
    Computable fun a => corollariesUpdateCondition_3 (d a) (H a) :=
  show Computable fun a => ((2 * d a + 1) * ((d a + 1) * H a)) ^ (2 * d a + 1) from
    computableGt_7
      (computableGt_5 (computableGtAdd_3 hd 2 1) (computableGt_5 (computableGtAdd_3 hd 1 1) hH
        |>.of_eq fun a => by rw [one_mul]))
      (computableGtAdd_3 hd 2 1)

private theorem computableGt_155 {d H b : α → ℕ} (hd : Computable d) (hH : Computable H)
    (hb : Computable b) : Computable fun a => corollariesUpdateCondition_17 (d a) (H a) (b a) :=
  show Computable fun a => corollariesUpdateCondition_3 (d a) (H a) + 18 * (d a + 1) * (b a + 1) from
    computableGt_6 (computableGt_267 hd hH)
      (computableGt_5 (computableGt_5 (Computable.const 18)
        ((computableGtAdd_3 hd 1 1).of_eq fun a => by rw [one_mul]))
        ((computableGtAdd_3 hb 1 1).of_eq fun a => by rw [one_mul]))

private theorem computableGt_273 {H : α → ℕ} (hH : Computable H) :
    Computable fun a => corollariesUpdateCondition_8 (H a) :=
  show Computable fun a => 2 * H a + 3 from computableGtAdd_3 hH 2 3

private theorem computableGt_272 {e : α → ℕ} (he : Computable e) :
    Computable fun a => corollariesUpdateCondition_34 (e a) :=
  show Computable fun a => 4 * (e a + 1) from
    computableGt_5 (Computable.const 4) ((computableGtAdd_3 he 1 1).of_eq fun a => by
      rw [one_mul])

private theorem computableGt_255 {e b : α → ℕ} (he : Computable e) (hb : Computable b) :
    Computable fun a => corollariesUpdateCondition_30 (e a) (b a) :=
  show Computable fun a => 12 * (corollariesUpdateCondition_34 (e a) + 1) * (b a + 1) from
    computableGt_5 (computableGt_5 (Computable.const 12)
        ((computableGtAdd_3 (computableGt_272 he) 1 1).of_eq fun a => by rw [one_mul]))
      ((computableGtAdd_3 hb 1 1).of_eq fun a => by rw [one_mul])

private theorem computableGt_219 {d H J l : α → ℕ} (hd : Computable d)
    (hH : Computable H) (hJImpl : Computable J) (hl : Computable l) :
    Computable fun a => corollariesUpdateCondition_12 (d a) (H a) (J a) (l a) :=
  show Computable fun a => ((d a + 1) * H a * (J a * l a + 1) ^ d a) ^ J a from
    computableGt_7
      (computableGt_5
        (computableGt_5 ((computableGtAdd_3 hd 1 1).of_eq fun a => by rw [one_mul]) hH)
        (computableGt_7 ((computableGtAdd_3 (computableGt_5 hJImpl hl) 1 1).of_eq fun a => by
          rw [one_mul]) hd))
      hJImpl

private theorem computableGt_279 {K : ℕ → ℕ → ℕ → ℕ}
    (hK : Computable fun x : ℕ × ℕ × ℕ => K x.1 x.2.1 x.2.2) {d H J : α → ℕ}
    (hd : Computable d) (hH : Computable H) (hJImpl : Computable J) :
    Computable fun a => corollariesUpdateCondition_18 K (d a) (H a) (J a) := by
  have hS := computableGt_219 hd hH hJImpl (computableGt_273 hH)
  have derivationInProof_134 : Computable fun a =>
      K (J a * d a) (corollariesUpdateCondition_12 (d a) (H a) (J a) (corollariesUpdateCondition_8 (H a))) 0 :=
    hK.comp (Computable.pair (computableGt_5 hJImpl hd) (Computable.pair hS (Computable.const 0)))
  exact computableGt_6
    (computableGt_5 (computableGt_5 hS (computableGt_7 (Computable.const 2)
      (computableGt_5 hJImpl hd))) derivationInProof_134) hS

private theorem computableGt_133 {d H e b : α → ℕ} (hd : Computable d)
    (hH : Computable H) (he : Computable e) (hb : Computable b) :
    Computable fun a => corollariesUpdateCondition_32 (d a) (H a) (e a) (b a) :=
  show Computable fun a => 12 * (b a + 1) *
      (corollariesUpdateCondition_34 (e a) * corollariesUpdateCondition_8 (H a) + d a * corollariesUpdateCondition_30 (e a) (b a)) +
        corollariesUpdateCondition_17 (d a) (H a) (b a) from
    computableGt_6
      (computableGt_5
        (computableGt_5 (Computable.const 12)
          ((computableGtAdd_3 hb 1 1).of_eq fun a => by rw [one_mul]))
        (computableGt_6 (computableGt_5 (computableGt_272 he) (computableGt_273 hH))
          (computableGt_5 hd (computableGt_255 he hb))))
      (computableGt_155 hd hH hb)

private theorem computableGt_192 {K : ℕ → ℕ → ℕ → ℕ}
    (hK : Computable fun x : ℕ × ℕ × ℕ => K x.1 x.2.1 x.2.2) {d H e b : α → ℕ}
    (hd : Computable d) (hH : Computable H) (he : Computable e) (hb : Computable b) :
    Computable fun a => corollariesUpdateCondition_7 K (d a) (H a) (e a) (b a) :=
  show Computable fun a => corollariesUpdateCondition_32 (d a) (H a) (e a) (b a) ^ (e a + 1) +
      corollariesUpdateCondition_30 (e a) (b a) * corollariesUpdateCondition_8 (H a) +
      9 * corollariesUpdateCondition_18 K (d a) (H a) (corollariesUpdateCondition_30 (e a) (b a)) *
        corollariesUpdateCondition_17 (d a) (H a) (b a) ^ (4 * e a + 5) + 1 from
    computableGt_6
      (computableGt_6
        (computableGt_6
          (computableGt_7 (computableGt_133 hd hH he hb)
            ((computableGtAdd_3 he 1 1).of_eq fun a => by rw [one_mul]))
          (computableGt_5 (computableGt_255 he hb) (computableGt_273 hH)))
        (computableGt_5
          (computableGt_5 (Computable.const 9)
            (computableGt_279 hK hd hH (computableGt_255 he hb)))
          (computableGt_7 (computableGt_155 hd hH hb) (computableGtAdd_3 he 4 5))))
      (Computable.const 1)

private theorem computableGt_290 {K : ℕ → ℕ → ℕ → ℕ}
    (hK : Computable fun x : ℕ × ℕ × ℕ => K x.1 x.2.1 x.2.2) {d H k e b : α → ℕ}
    (hd : Computable d) (hH : Computable H) (hk : Computable k) (he : Computable e)
    (hb : Computable b) :
    Computable fun a => powerFreeShortIntervalThreshold K (d a) (H a) (k a) (e a) (b a) :=
  show Computable fun a => corollariesUpdateCondition_7 K (d a) (H a) (e a) (b a) +
      (3 * (b a + 1) * 4 ^ (k a * corollariesUpdateCondition_17 (d a) (H a) (b a))) ^ (e a + 1) from
    computableGt_6 (computableGt_192 hK hd hH he hb)
      (computableGt_7
        (computableGt_5
          (computableGt_5 (Computable.const 3)
            ((computableGtAdd_3 hb 1 1).of_eq fun a => by rw [one_mul]))
          (computableGt_7 (Computable.const 4)
            (computableGt_5 hk (computableGt_155 hd hH hb))))
        ((computableGtAdd_3 he 1 1).of_eq fun a => by rw [one_mul]))

private theorem computableGt_163 {d H : α → ℕ} (hd : Computable d)
    (hH : Computable H) : Computable fun a => corollariesUpdateCondition_9 (d a) (H a) :=
  show Computable fun a => corollariesUpdateCondition_3 (d a) (H a) + 2 * d a + 2 from
    computableGt_6 (computableGt_6 (computableGt_267 hd hH)
      (computableGt_5 (Computable.const 2) hd)) (Computable.const 2)

theorem computableGtComputable_3 : ComputableCondition_73 := by
  intro K hK
  refine ⟨?_, ?_, ?_⟩
  · exact computableGt_290 hK Computable.fst (Computable.fst.comp Computable.snd)
      (Computable.fst.comp (Computable.snd.comp Computable.snd))
      (Computable.fst.comp (Computable.snd.comp (Computable.snd.comp Computable.snd)))
      (Computable.snd.comp (Computable.snd.comp (Computable.snd.comp Computable.snd)))
  · have hd : Computable fun x : ℕ × ℕ × ℕ => x.1 := Computable.fst
    have hH : Computable fun x : ℕ × ℕ × ℕ => x.2.1 := Computable.fst.comp Computable.snd
    have hk : Computable fun x : ℕ × ℕ × ℕ => x.2.2 := Computable.snd.comp Computable.snd
    exact computableGt_290 hK hd hH hk (Computable.const 0)
      (computableGt_5 (Computable.const 4) (computableGt_7 (Computable.const 4)
        (computableGt_5 hk (computableGt_163 hd hH))))
  · exact computableGt_290 hK (Computable.const 1) (Computable.const 1)
      (Computable.const 2) Computable.fst Computable.snd

end Corollaries.PowerFreeValues
