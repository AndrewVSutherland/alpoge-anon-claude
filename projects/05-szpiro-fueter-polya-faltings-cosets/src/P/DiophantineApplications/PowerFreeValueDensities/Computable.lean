module

public import P.DiophantineApplications.PowerFreeValueDensities.CorollariesUpdateConditionCondition3

@[expose] public section

namespace Corollaries.PowerFreeValues

open Finset

variable {α : Type}

private def corollariesUpdateCondition_38 (m : ℕ → α → α) (n : ℕ) (x : α) : ℕ → α
  | 0 => x
  | k + 1 => m (n - 1 - k) (corollariesUpdateCondition_38 m n x k)

private def stepInProof_18 (g : α → ℕ) (m : ℕ → α → α) (step : ℕ → α → ℕ → ℕ) (n : ℕ) (x : α) :
    ℕ → ℕ
  | 0 => g (corollariesUpdateCondition_38 m n x n)
  | j + 1 => step j (corollariesUpdateCondition_38 m n x (n - 1 - j)) (stepInProof_18 g m step n x j)

private theorem subIdentity_273 (m : ℕ → α → α) {n j : ℕ} (x : α) (hj : j + 1 ≤ n) :
    corollariesUpdateCondition_38 m n x (n - j) = m j (corollariesUpdateCondition_38 m n x (n - 1 - j)) := by
  obtain ⟨k, hk⟩ : ∃ k, n - j = k + 1 := ⟨n - 1 - j, by omega⟩
  rw [hk, corollariesUpdateCondition_38, show n - 1 - k = j by omega, show n - 1 - j = k by omega]

private theorem stepEqSub_5 {f : ℕ → α → ℕ} {g : α → ℕ} {m : ℕ → α → α}
    {step : ℕ → α → ℕ → ℕ} (h0 : ∀ y, f 0 y = g y)
    (hs : ∀ l y, f (l + 1) y = step l y (f l (m l y))) (n : ℕ) (x : α) :
    ∀ j, j ≤ n → stepInProof_18 g m step n x j = f j (corollariesUpdateCondition_38 m n x (n - j))
  | 0, _ => by rw [stepInProof_18, h0, Nat.sub_zero]
  | j + 1, hj => by
    rw [stepInProof_18, stepEqSub_5 h0 hs n x j (by omega), subIdentity_273 m x hj, hs,
      show n - (j + 1) = n - 1 - j by omega]

variable [Primcodable α]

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

private theorem computableGtSearchProcedure {f g : α → ℕ} (hf : Computable f) (hg : Computable g) :
    Computable fun a => f a - g a :=
  Primrec.nat_sub.to_comp.comp hf hg

private theorem computableGtSucc {f : α → ℕ} (hf : Computable f) : Computable fun a => f a + 1 :=
  computableGt_6 hf (Computable.const 1)

private theorem computableGtRange_2 {t : α → ℕ → ℕ} (ht : Computable fun p : α × ℕ => t p.1 p.2)
    {r : α → ℕ} (hr : Computable r) : Computable fun a => ∑ i ∈ range (r a), t a i := by
  refine (Computable.nat_rec (f := r) (g := fun _ => 0) (h := fun a q => q.2 + t a q.1) hr
    (Computable.const 0) (computableGt_6 (Computable.snd.comp Computable.snd)
      (ht.comp (Computable.fst.pair (Computable.fst.comp Computable.snd)))).to₂).of_eq ?_
  intro a
  dsimp only
  induction r a with
  | zero => rfl
  | succ k ih => rw [sum_range_succ, ← ih]

private theorem computableGt_176 {m : ℕ → α → α}
    (hm : Computable fun p : ℕ × α => m p.1 p.2) :
    Computable fun q : (ℕ × α) × ℕ => corollariesUpdateCondition_38 m q.1.1 q.1.2 q.2 := by
  have q1Impl : Computable fun q : (ℕ × α) × ℕ => q.1 := Computable.fst
  have q2Impl : Computable fun q : (ℕ × α) × ℕ => q.2 := Computable.snd
  have r1 : Computable fun r : ((ℕ × α) × ℕ) × ℕ × α => r.1 := Computable.fst
  have r2 : Computable fun r : ((ℕ × α) × ℕ) × ℕ × α => r.2 := Computable.snd
  have hd := computableGtSearchProcedure (computableGtSearchProcedure (Computable.fst.comp (Computable.fst.comp r1))
    (Computable.const 1)) (Computable.fst.comp r2)
  have hnext := hm.comp (hd.pair (Computable.snd.comp r2))
  refine (Computable.nat_rec (f := fun q : (ℕ × α) × ℕ => q.2) (g := fun q => q.1.2)
    (h := fun q p => m (q.1.1 - 1 - p.1) p.2) q2Impl (Computable.snd.comp q1Impl) hnext.to₂).of_eq ?_
  rintro ⟨⟨n, x⟩, k⟩
  dsimp only
  induction k with
  | zero => rfl
  | succ k ih => exact congrArg (m (n - 1 - k)) ih

private theorem computableGtStep {g : α → ℕ} {m : ℕ → α → α} {step : ℕ → α → ℕ → ℕ}
    (hg : Computable g) (hm : Computable fun p : ℕ × α => m p.1 p.2)
    (hstepImpl : Computable fun p : ℕ × α × ℕ => step p.1 p.2.1 p.2.2) :
    Computable fun q : (ℕ × α) × ℕ => stepInProof_18 g m step q.1.1 q.1.2 q.2 := by
  have hA := computableGt_176 hm
  have q1Impl : Computable fun q : (ℕ × α) × ℕ => q.1 := Computable.fst
  have q2Impl : Computable fun q : (ℕ × α) × ℕ => q.2 := Computable.snd
  have r1 : Computable fun r : ((ℕ × α) × ℕ) × ℕ × ℕ => r.1 := Computable.fst
  have r2 : Computable fun r : ((ℕ × α) × ℕ) × ℕ × ℕ => r.2 := Computable.snd
  have hSDvdSub_2 := Computable.fst.comp r1
  have hSDvdSub := Computable.fst.comp r2
  have hbase := hg.comp (hA.comp (q1Impl.pair (Computable.fst.comp q1Impl)))
  have hd := computableGtSearchProcedure (computableGtSearchProcedure (Computable.fst.comp hSDvdSub_2) (Computable.const 1)) hSDvdSub
  have hnext := hstepImpl.comp (hSDvdSub.pair ((hA.comp (hSDvdSub_2.pair hd)).pair (Computable.snd.comp r2)))
  refine (Computable.nat_rec (f := fun q : (ℕ × α) × ℕ => q.2)
    (g := fun q => g (corollariesUpdateCondition_38 m q.1.1 q.1.2 q.1.1))
    (h := fun q p => step p.1 (corollariesUpdateCondition_38 m q.1.1 q.1.2 (q.1.1 - 1 - p.1)) p.2) q2Impl
    hbase hnext.to₂).of_eq ?_
  rintro ⟨⟨n, x⟩, k⟩
  dsimp only
  induction k with
  | zero => rfl
  | succ k ih => exact congrArg (step k (corollariesUpdateCondition_38 m n x (n - 1 - k))) ih

private theorem computableGt_138 {f : ℕ → α → ℕ} {g : α → ℕ} {m : ℕ → α → α}
    {step : ℕ → α → ℕ → ℕ} (hg : Computable g) (hm : Computable fun p : ℕ × α => m p.1 p.2)
    (hstepImpl : Computable fun p : ℕ × α × ℕ => step p.1 p.2.1 p.2.2) (h0 : ∀ y, f 0 y = g y)
    (hs : ∀ l y, f (l + 1) y = step l y (f l (m l y))) :
    Computable fun p : ℕ × α => f p.1 p.2 := by
  have hidImpl : Computable fun p : ℕ × α => p := Computable.id
  have hfst : Computable fun p : ℕ × α => p.1 := Computable.fst
  refine ((computableGtStep hg hm hstepImpl).comp (hidImpl.pair hfst)).of_eq fun p => ?_
  change stepInProof_18 g m step p.1 p.2 p.1 = f p.1 p.2
  rw [stepEqSub_5 h0 hs p.1 p.2 p.1 le_rfl, Nat.sub_self, corollariesUpdateCondition_38]

private theorem computableGt_169 {n e H : α → ℕ} (hn : Computable n) (he : Computable e)
    (hH : Computable H) : Computable fun x => corollariesUpdateCondition_11 (n x) (e x) (H x) :=
  computableGt_5 (computableGt_7 (Computable.const 2) (computableGt_7 (computableGtSucc he) hn))
    (computableGt_5 (computableGt_7 (computableGtSucc he) hn) hH)

private theorem computableGt_206 {e : α → ℕ} (he : Computable e) :
    Computable fun x => corollariesUpdateCondition_4 (e x) :=
  computableGt_6 (computableGt_5 (computableGt_5 (Computable.const 2) he) he) he

private theorem computableGt_178 {n e H : α → ℕ} (hn : Computable n) (he : Computable e)
    (hH : Computable H) : Computable fun x => corollariesUpdateCondition_6 (n x) (e x) (H x) :=
  computableGt_7
    (computableGt_5
     (computableGt_5
      (computableGt_5 (computableGtSucc (computableGt_5 (Computable.const 2) he))
       (computableGt_7
        (computableGtSucc (computableGt_5 (computableGt_5 (Computable.const 2) he) he)) hn))
      (computableGtSucc he)) hH) (computableGtSucc (computableGt_5 (Computable.const 2) he))

private theorem computableGt_196 {e : α → ℕ} (he : Computable e) :
    Computable fun x => corollariesUpdateCondition_21 (e x) :=
  computableGt_6 (computableGt_206 he) he

private theorem computableGtSInf {n e H : α → ℕ} (hn : Computable n) (he : Computable e)
    (hH : Computable H) : Computable fun x => sInfInProof (n x) (e x) (H x) :=
  computableGt_5 (computableGt_5 (computableGt_7 (computableGtSucc he) hn) hH)
    (computableGt_178 hn he hH)

private theorem computableGt_170 {s e : α → ℕ} (hs : Computable s) (he : Computable e) :
    Computable fun x => corollariesUpdateCondition_26 (s x) (e x) :=
  computableGt_5 hs (computableGt_206 he)

private theorem computableGt_127 {s n e H : α → ℕ} (hs : Computable s) (hn : Computable n)
    (he : Computable e) (hH : Computable H) :
    Computable fun x => corollariesUpdateCondition_20 (s x) (n x) (e x) (H x) := by
  have base : Computable fun p : ℕ × ℕ × ℕ × ℕ =>
      corollariesUpdateCondition_20 p.1 p.2.1 p.2.2.1 p.2.2.2 := by
    have g0Impl : Computable fun p : ℕ × ℕ × ℕ => p.1 := Computable.fst
    have g1 : Computable fun p : ℕ × ℕ × ℕ => p.2.1 := Computable.fst.comp Computable.snd
    have g2 : Computable fun p : ℕ × ℕ × ℕ => p.2.2 := Computable.snd.comp Computable.snd
    have mt : Computable fun p : ℕ × ℕ × ℕ × ℕ => p.2 := Computable.snd
    have m1 := g0Impl.comp mt
    have prodEqMul := g1.comp mt
    have maxLeMaxRightMap := g2.comp mt
    have st : Computable fun p : ℕ × (ℕ × ℕ × ℕ) × ℕ => p.2.1 := Computable.fst.comp Computable.snd
    have s1 := g0Impl.comp st
    have s2 := g1.comp st
    have s3Impl := g2.comp st
    have s4Impl : Computable fun p : ℕ × (ℕ × ℕ × ℕ) × ℕ => p.2.2 := Computable.snd.comp Computable.snd
    refine computableGt_138
      (f := fun s (x : ℕ × ℕ × ℕ) => corollariesUpdateCondition_20 s x.1 x.2.1 x.2.2)
      (g := fun x => x.2.2)
      (m := fun _ x => (x.1, x.2.1, corollariesUpdateCondition_11 (x.1 + 1) x.2.1 x.2.2))
      (step := fun _ x v => (corollariesUpdateCondition_4 x.2.1 + 1) ^ x.1 *
        corollariesUpdateCondition_6 x.1 x.2.1 (corollariesUpdateCondition_11 (x.1 + 1) x.2.1 x.2.2) * v + x.2.2)
      ?_ ?_ ?_ (fun _ => rfl) (fun _ _ => rfl)
    · exact g2
    · exact Computable.pair m1
              (Computable.pair prodEqMul (computableGt_169 (computableGtSucc m1) prodEqMul maxLeMaxRightMap))
    · exact computableGt_6
              (computableGt_5
               (computableGt_5 (computableGt_7 (computableGtSucc (computableGt_206 s2)) s1)
                (computableGt_178 s1 s2
                 (computableGt_169 (computableGtSucc s1) s2 s3Impl))) s4Impl) s3Impl
  exact base.comp (hs.pair (hn.pair (he.pair hH)))

private theorem computableGt_137 {n e : α → ℕ} (hn : Computable n) (he : Computable e) :
    Computable fun x => corollariesUpdateCondition_15 (n x) (e x) :=
  computableGt_5 (computableGt_7 (Computable.const 2) hn) (computableGtSucc he)

private theorem computableGt_150 {n E RelativeInequalityAtEquivCondition e a : α → ℕ} (hn : Computable n)
    (hE : Computable E) (computableInProof_142 : Computable RelativeInequalityAtEquivCondition) (he : Computable e) (ha : Computable a) :
    Computable fun x => corollariesUpdateCondition_19 (n x) (E x) (RelativeInequalityAtEquivCondition x) (e x) (a x) :=
  computableGt_6
    (computableGt_6
     (computableGt_6 computableInProof_142
      (computableGt_5 (computableGt_5 (Computable.const 2) he) (computableGt_137 hn hE)))
     (computableGt_137 hn hE))
    (computableGt_5 (computableGt_5 (Computable.const 2) he)
     (computableGtSucc (computableGt_5 (computableGtSucc ha) (computableGtSucc hE))))

private theorem computableGt_167 {n E RelativeInequalityAtEquivCondition a z : α → ℕ} (hn : Computable n)
    (hE : Computable E) (computableInProof_142 : Computable RelativeInequalityAtEquivCondition) (ha : Computable a) (hz : Computable z) :
    Computable fun x => corollariesUpdateCondition_16 (n x) (E x) (RelativeInequalityAtEquivCondition x) (a x) (z x) :=
  computableGtSucc
    (computableGt_6 (computableGt_7 hz (computableGtSucc ha))
     (computableGt_5 (computableGt_5 (computableGt_7 (computableGtSucc hE) hn) computableInProof_142)
      (computableGt_7 (Computable.const 2) hE)))

private theorem computableGt_245 {n s e H a : α → ℕ} (hn : Computable n) (hs : Computable s)
    (he : Computable e) (hH : Computable H) (ha : Computable a) :
    Computable fun x => corollariesUpdateCondition_10 (n x) (s x) (e x) (H x) (a x) := by
  have base : Computable fun p : ℕ × ℕ × ℕ × ℕ × ℕ =>
      corollariesUpdateCondition_10 p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2 := by
    have g0Impl : Computable fun p : ℕ × ℕ × ℕ × ℕ => p.1 := Computable.fst
    have g1 : Computable fun p : ℕ × ℕ × ℕ × ℕ => p.2.1 := Computable.fst.comp Computable.snd
    have g2 : Computable fun p : ℕ × ℕ × ℕ × ℕ => p.2.2.1 :=
      Computable.fst.comp (Computable.snd.comp Computable.snd)
    have continuousLinearMapInProof : Computable fun p : ℕ × ℕ × ℕ × ℕ => p.2.2.2 :=
      Computable.snd.comp (Computable.snd.comp Computable.snd)
    have mt : Computable fun p : ℕ × ℕ × ℕ × ℕ × ℕ => p.2 := Computable.snd
    have m1 := g0Impl.comp mt
    have prodEqMul := g1.comp mt
    have maxLeMaxRightMap := g2.comp mt
    have modelInProof := continuousLinearMapInProof.comp mt
    have s0 : Computable fun p : ℕ × (ℕ × ℕ × ℕ × ℕ) × ℕ => p.1 := Computable.fst
    have st : Computable fun p : ℕ × (ℕ × ℕ × ℕ × ℕ) × ℕ => p.2.1 :=
      Computable.fst.comp Computable.snd
    have s1 := g0Impl.comp st
    have s2 := g1.comp st
    have s3Impl := g2.comp st
    have s4Impl := continuousLinearMapInProof.comp st
    have cardGt : Computable fun p : ℕ × (ℕ × ℕ × ℕ × ℕ) × ℕ => p.2.2 :=
      Computable.snd.comp Computable.snd
    refine computableGt_138
      (f := fun n (x : ℕ × ℕ × ℕ × ℕ) => corollariesUpdateCondition_10 n x.1 x.2.1 x.2.2.1 x.2.2.2)
      (g := fun x => x.2.2.1)
      (m := fun _ x => (x.1 * (x.2.1 + 1), x.2.1, x.2.2.1, x.2.2.2))
      (step := fun n x v => v +
        x.1 * corollariesUpdateCondition_19 n (corollariesUpdateCondition_26 x.1 x.2.1) (corollariesUpdateCondition_20 x.1 n x.2.1 x.2.2.1) x.2.1
          x.2.2.2)
      ?_ ?_ ?_ (fun _ => rfl) (fun _ _ => rfl)
    · exact g2
    · exact Computable.pair (computableGt_5 m1 (computableGtSucc prodEqMul))
              (Computable.pair prodEqMul (Computable.pair maxLeMaxRightMap modelInProof))
    · exact computableGt_6 cardGt
              (computableGt_5 s1
               (computableGt_150 s0 (computableGt_170 s1 s2)
                (computableGt_127 s1 s0 s2 s3Impl) s2 s4Impl))
  exact base.comp (hn.pair (hs.pair (he.pair (hH.pair ha))))

private theorem computableGt_144 {n s e H a z : α → ℕ} (hn : Computable n)
    (hs : Computable s) (he : Computable e) (hH : Computable H) (ha : Computable a)
    (hz : Computable z) :
    Computable fun x => corollariesUpdateCondition_25 (n x) (s x) (e x) (H x) (a x) (z x) := by
  have base : Computable fun p : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ =>
      corollariesUpdateCondition_25 p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2 := by
    have g0Impl : Computable fun p : ℕ × ℕ × ℕ × ℕ × ℕ => p.1 := Computable.fst
    have g1 : Computable fun p : ℕ × ℕ × ℕ × ℕ × ℕ => p.2.1 := Computable.fst.comp Computable.snd
    have g2 : Computable fun p : ℕ × ℕ × ℕ × ℕ × ℕ => p.2.2.1 :=
      Computable.fst.comp (Computable.snd.comp Computable.snd)
    have continuousLinearMapInProof : Computable fun p : ℕ × ℕ × ℕ × ℕ × ℕ => p.2.2.2.1 :=
      Computable.fst.comp (Computable.snd.comp (Computable.snd.comp Computable.snd))
    have subgroupInProof_2 : Computable fun p : ℕ × ℕ × ℕ × ℕ × ℕ => p.2.2.2.2 :=
      Computable.snd.comp (Computable.snd.comp (Computable.snd.comp Computable.snd))
    have mt : Computable fun p : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ => p.2 := Computable.snd
    have m1 := g0Impl.comp mt
    have prodEqMul := g1.comp mt
    have maxLeMaxRightMap := g2.comp mt
    have modelInProof := continuousLinearMapInProof.comp mt
    have sizeInProof := subgroupInProof_2.comp mt
    have s0 : Computable fun p : ℕ × (ℕ × ℕ × ℕ × ℕ × ℕ) × ℕ => p.1 := Computable.fst
    have st : Computable fun p : ℕ × (ℕ × ℕ × ℕ × ℕ × ℕ) × ℕ => p.2.1 :=
      Computable.fst.comp Computable.snd
    have s1 := g0Impl.comp st
    have s2 := g1.comp st
    have s3Impl := g2.comp st
    have s4Impl := continuousLinearMapInProof.comp st
    have cardGt := subgroupInProof_2.comp st
    have synthInstanceCheckSynthOrder : Computable fun p : ℕ × (ℕ × ℕ × ℕ × ℕ × ℕ) × ℕ => p.2.2 :=
      Computable.snd.comp Computable.snd
    refine computableGt_138
      (f := fun n (x : ℕ × ℕ × ℕ × ℕ × ℕ) =>
        corollariesUpdateCondition_25 n x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2)
      (g := fun _ => 0)
      (m := fun _ x => (x.1 * (x.2.1 + 1), x.2.1, x.2.2.1, x.2.2.2.1, x.2.2.2.2))
      (step := fun n x v => v +
        corollariesUpdateCondition_16 n (corollariesUpdateCondition_26 x.1 x.2.1) (corollariesUpdateCondition_20 x.1 n x.2.1 x.2.2.1)
          x.2.2.2.1 x.2.2.2.2)
      ?_ ?_ ?_ (fun _ => rfl) (fun _ _ => rfl)
    · exact Computable.const 0
    · exact Computable.pair (computableGt_5 m1 (computableGtSucc prodEqMul))
              (Computable.pair prodEqMul (Computable.pair maxLeMaxRightMap (Computable.pair modelInProof sizeInProof)))
    · exact computableGt_6 synthInstanceCheckSynthOrder
              (computableGt_167 s0 (computableGt_170 s1 s2)
               (computableGt_127 s1 s0 s2 s3Impl) s4Impl cardGt)
  exact base.comp (hn.pair (hs.pair (he.pair (hH.pair (ha.pair hz)))))

private theorem computableGt_209 {r A a : α → ℕ} (hr : Computable r) (hA : Computable A)
    (ha : Computable a) : Computable fun x => corollariesUpdateCondition_22 (r x) (A x) (a x) :=
  computableGt_5 hr
    (computableGt_5 (computableGt_5 (computableGt_5 (Computable.const 2) hr) (computableGtSucc ha))
     (computableGtSucc
      (computableGt_6
       (computableGt_5 (Computable.const 3)
        (computableGt_6 (computableGt_6 (computableGtSucc hr) hA)
         (computableGt_6 (computableGtSucc (Computable.const 1)) (Computable.const 2))))
       (computableGt_5
        (computableGt_5 (Computable.const 2) (computableGt_7 hr (Computable.const 2)))
        (computableGt_6 (Computable.const 2) hA)))))

private theorem computableGt_227 {r b : α → ℕ} (hr : Computable r) (hb : Computable b) :
    Computable fun x => corollariesUpdateCondition_23 (r x) (b x) :=
  computableGt_5 (computableGt_5 (Computable.const 18) (computableGtSucc hr)) (computableGtSucc hb)

private theorem computableGt_264 {r A a b : α → ℕ} (hr : Computable r)
    (hA : Computable A) (ha : Computable a) (hb : Computable b) :
    Computable fun x => corollariesUpdateCondition_31 (r x) (A x) (a x) (b x) :=
  computableGtSucc
    (computableGt_5 (computableGt_5 (Computable.const 6) (computableGt_209 hr hA ha))
     (computableGtSucc hb))

private theorem computableGt_134 {C : ℕ → ℕ → ℕ → ℕ → ℕ}
    (hC : Computable fun x : ℕ × ℕ × ℕ × ℕ => C x.1 x.2.1 x.2.2.1 x.2.2.2) {s J : α → ℕ}
    (hs : Computable s) (hJImpl : Computable J) : Computable fun x => corollariesUpdateCondition_14 C (s x) (J x) :=
  computableGt_6 (hC.comp (hJImpl.pair ((computableGt_7 hJImpl hJImpl).pair (hs.pair (Computable.const 0)))))
    (computableGt_5 hJImpl hJImpl)

private theorem computableGt_225 {C : ℕ → ℕ → ℕ → ℕ → ℕ}
    (hC : Computable fun x : ℕ × ℕ × ℕ × ℕ => C x.1 x.2.1 x.2.2.1 x.2.2.2) {r a J : α → ℕ}
    (hr : Computable r) (ha : Computable a) (hJImpl : Computable J) :
    Computable fun x => rangeInProof_30 C (r x) (a x) (J x) := by
  have hi : Computable fun p : α × ℕ => p.2 := Computable.snd
  have hJ' : Computable fun p : α × ℕ => J p.1 := hJImpl.comp Computable.fst
  have hsum : Computable fun x => ∑ i ∈ range (r x + 1), corollariesUpdateCondition_14 C i (J x) :=
    computableGtRange_2 (t := fun x i => corollariesUpdateCondition_14 C i (J x))
      (computableGt_134 hC hi hJ') (computableGtSucc hr)
  exact computableGt_6
          (computableGt_7 (Computable.const 3)
           (computableGt_6
            (computableGt_6 (Computable.const 4)
             (computableGt_5 (computableGt_5 (Computable.const 2) hJImpl) hJImpl)) hsum))
          (computableGt_7 (computableGtSucc hJImpl)
           (computableGt_5 (Computable.const 2) (computableGtSucc ha)))

private theorem computableGt_195 {C : ℕ → ℕ → ℕ → ℕ → ℕ}
    (hC : Computable fun x : ℕ × ℕ × ℕ × ℕ => C x.1 x.2.1 x.2.2.1 x.2.2.2) {r A a b z : α → ℕ}
    (hr : Computable r) (hA : Computable A) (ha : Computable a) (hb : Computable b)
    (hz : Computable z) :
    Computable fun x => rangeInProof_33 C (r x) (A x) (a x) (b x) (z x) :=
  computableGt_6
    (computableGt_6
     (computableGt_6
      (computableGt_225 hC hr ha (computableGt_264 hr hA ha hb))
      (computableGt_7 hz (computableGt_5 (Computable.const 2) (computableGtSucc ha))))
     (computableGt_7
      (computableGt_5 (computableGt_5 (Computable.const 6) (computableGtSucc hb))
       (computableGt_6 (computableGt_209 hr hA ha)
        (computableGt_5 hr (computableGt_264 hr hA ha hb)))) (computableGtSucc ha)))
    (computableGt_264 hr hA ha hb)

private theorem computableGt_257 {n e H a b : α → ℕ} (hn : Computable n) (he : Computable e)
    (hH : Computable H) (ha : Computable a) (hb : Computable b) :
    Computable fun x => arithmeticAbelianHeights_15 (n x) (e x) (H x) (a x) (b x) := by
  have base : Computable fun p : ℕ × ℕ × ℕ × ℕ × ℕ =>
      arithmeticAbelianHeights_15 p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2 := by
    have g0Impl : Computable fun p : ℕ × ℕ × ℕ × ℕ => p.1 := Computable.fst
    have g1 : Computable fun p : ℕ × ℕ × ℕ × ℕ => p.2.1 := Computable.fst.comp Computable.snd
    have g2 : Computable fun p : ℕ × ℕ × ℕ × ℕ => p.2.2.1 :=
      Computable.fst.comp (Computable.snd.comp Computable.snd)
    have continuousLinearMapInProof : Computable fun p : ℕ × ℕ × ℕ × ℕ => p.2.2.2 :=
      Computable.snd.comp (Computable.snd.comp Computable.snd)
    have m0 : Computable fun p : ℕ × ℕ × ℕ × ℕ × ℕ => p.1 := Computable.fst
    have mt : Computable fun p : ℕ × ℕ × ℕ × ℕ × ℕ => p.2 := Computable.snd
    have m1 := g0Impl.comp mt
    have prodEqMul := g1.comp mt
    have maxLeMaxRightMap := g2.comp mt
    have modelInProof := continuousLinearMapInProof.comp mt
    have s0 : Computable fun p : ℕ × (ℕ × ℕ × ℕ × ℕ) × ℕ => p.1 := Computable.fst
    have st : Computable fun p : ℕ × (ℕ × ℕ × ℕ × ℕ) × ℕ => p.2.1 :=
      Computable.fst.comp Computable.snd
    have s1 := g0Impl.comp st
    have s2 := g1.comp st
    have s3Impl := g2.comp st
    have s4Impl := continuousLinearMapInProof.comp st
    have cardGt : Computable fun p : ℕ × (ℕ × ℕ × ℕ × ℕ) × ℕ => p.2.2 :=
      Computable.snd.comp Computable.snd
    refine computableGt_138
      (f := fun n (x : ℕ × ℕ × ℕ × ℕ) => arithmeticAbelianHeights_15 n x.1 x.2.1 x.2.2.1 x.2.2.2)
      (g := fun x => x.2.1)
      (m := fun n x => (x.1, corollariesUpdateCondition_11 (n + 1) x.1 x.2.1, x.2.2.1, 4 * x.2.2.2 + 3))
      (step := fun n x v => v +
        4 * (x.2.2.2 + 1) * corollariesUpdateCondition_10 (n + 1) 2 x.1 (corollariesUpdateCondition_11 (n + 1) x.1 x.2.1) x.2.2.1 +
        4 * (x.2.2.2 + 1) * corollariesUpdateCondition_10 (n + 1) 2 (corollariesUpdateCondition_21 x.1)
          (sInfInProof n x.1 (corollariesUpdateCondition_11 (n + 1) x.1 x.2.1)) x.2.2.1 +
        corollariesUpdateCondition_23 x.1 (4 * x.2.2.2 + 3))
      ?_ ?_ ?_ (fun _ => rfl) (fun _ _ => rfl)
    · exact g1
    · exact Computable.pair m1
              (Computable.pair (computableGt_169 (computableGtSucc m0) m1 prodEqMul)
               (Computable.pair maxLeMaxRightMap
                (computableGt_6 (computableGt_5 (Computable.const 4) modelInProof) (Computable.const 3))))
    · exact computableGt_6
              (computableGt_6
               (computableGt_6 cardGt
                (computableGt_5 (computableGt_5 (Computable.const 4) (computableGtSucc s4Impl))
                 (computableGt_245 (computableGtSucc s0) (Computable.const 2) s1
                  (computableGt_169 (computableGtSucc s0) s1 s2) s3Impl)))
               (computableGt_5 (computableGt_5 (Computable.const 4) (computableGtSucc s4Impl))
                (computableGt_245 (computableGtSucc s0) (Computable.const 2)
                 (computableGt_196 s1)
                 (computableGtSInf s0 s1 (computableGt_169 (computableGtSucc s0) s1 s2))
                 s3Impl)))
              (computableGt_227 s1
               (computableGt_6 (computableGt_5 (Computable.const 4) s4Impl) (Computable.const 3)))
  exact base.comp (hn.pair (he.pair (hH.pair (ha.pair hb))))

private theorem computableGt_291 {C : ℕ → ℕ → ℕ → ℕ → ℕ}
    (hC : Computable fun x : ℕ × ℕ × ℕ × ℕ => C x.1 x.2.1 x.2.2.1 x.2.2.2) {n e H a b : α → ℕ}
    (hn : Computable n) (he : Computable e) (hH : Computable H) (ha : Computable a)
    (hb : Computable b) : Computable fun x => sInfRange C (n x) (e x) (H x) (a x) (b x) := by
  have base : Computable fun p : ℕ × ℕ × ℕ × ℕ × ℕ =>
      sInfRange C p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2 := by
    have g0Impl : Computable fun p : ℕ × ℕ × ℕ × ℕ => p.1 := Computable.fst
    have g1 : Computable fun p : ℕ × ℕ × ℕ × ℕ => p.2.1 := Computable.fst.comp Computable.snd
    have g2 : Computable fun p : ℕ × ℕ × ℕ × ℕ => p.2.2.1 :=
      Computable.fst.comp (Computable.snd.comp Computable.snd)
    have continuousLinearMapInProof : Computable fun p : ℕ × ℕ × ℕ × ℕ => p.2.2.2 :=
      Computable.snd.comp (Computable.snd.comp Computable.snd)
    have m0 : Computable fun p : ℕ × ℕ × ℕ × ℕ × ℕ => p.1 := Computable.fst
    have mt : Computable fun p : ℕ × ℕ × ℕ × ℕ × ℕ => p.2 := Computable.snd
    have m1 := g0Impl.comp mt
    have prodEqMul := g1.comp mt
    have maxLeMaxRightMap := g2.comp mt
    have modelInProof := continuousLinearMapInProof.comp mt
    have s0 : Computable fun p : ℕ × (ℕ × ℕ × ℕ × ℕ) × ℕ => p.1 := Computable.fst
    have st : Computable fun p : ℕ × (ℕ × ℕ × ℕ × ℕ) × ℕ => p.2.1 :=
      Computable.fst.comp Computable.snd
    have s1 := g0Impl.comp st
    have s2 := g1.comp st
    have s3Impl := g2.comp st
    have s4Impl := continuousLinearMapInProof.comp st
    have cardGt : Computable fun p : ℕ × (ℕ × ℕ × ℕ × ℕ) × ℕ => p.2.2 :=
      Computable.snd.comp Computable.snd
    refine computableGt_138
      (f := fun n (x : ℕ × ℕ × ℕ × ℕ) => sInfRange C n x.1 x.2.1 x.2.2.1 x.2.2.2)
      (g := fun _ => 0)
      (m := fun n x => (x.1, corollariesUpdateCondition_11 (n + 1) x.1 x.2.1, x.2.2.1, 4 * x.2.2.2 + 3))
      (step := fun n x v => v +
        corollariesUpdateCondition_25 (n + 1) 2 x.1 (corollariesUpdateCondition_11 (n + 1) x.1 x.2.1) x.2.2.1
          (arithmeticAbelianHeights_15 (n + 1) x.1 x.2.1 x.2.2.1 x.2.2.2) +
        corollariesUpdateCondition_25 (n + 1) 2 (corollariesUpdateCondition_21 x.1)
          (sInfInProof n x.1 (corollariesUpdateCondition_11 (n + 1) x.1 x.2.1)) x.2.2.1
          (arithmeticAbelianHeights_15 (n + 1) x.1 x.2.1 x.2.2.1 x.2.2.2) +
        rangeInProof_33 C x.1 (x.1 + 1) x.2.2.1 (4 * x.2.2.2 + 3)
          (arithmeticAbelianHeights_15 (n + 1) x.1 x.2.1 x.2.2.1 x.2.2.2) +
        (x.1 + 1) ^ (n + 1) * corollariesUpdateCondition_11 (n + 1) x.1 x.2.1 + 2)
      ?_ ?_ ?_ (fun _ => rfl) (fun _ _ => rfl)
    · exact Computable.const 0
    · exact Computable.pair m1
              (Computable.pair (computableGt_169 (computableGtSucc m0) m1 prodEqMul)
               (Computable.pair maxLeMaxRightMap
                (computableGt_6 (computableGt_5 (Computable.const 4) modelInProof) (Computable.const 3))))
    · exact computableGt_6
              (computableGt_6
               (computableGt_6
                (computableGt_6
                 (computableGt_6 cardGt
                  (computableGt_144 (computableGtSucc s0) (Computable.const 2) s1
                   (computableGt_169 (computableGtSucc s0) s1 s2) s3Impl
                   (computableGt_257 (computableGtSucc s0) s1 s2 s3Impl s4Impl)))
                 (computableGt_144 (computableGtSucc s0) (Computable.const 2)
                  (computableGt_196 s1)
                  (computableGtSInf s0 s1 (computableGt_169 (computableGtSucc s0) s1 s2))
                  s3Impl (computableGt_257 (computableGtSucc s0) s1 s2 s3Impl s4Impl)))
                (computableGt_195 hC s1 (computableGtSucc s1) s3Impl
                 (computableGt_6 (computableGt_5 (Computable.const 4) s4Impl) (Computable.const 3))
                 (computableGt_257 (computableGtSucc s0) s1 s2 s3Impl s4Impl)))
               (computableGt_5 (computableGt_7 (computableGtSucc s1) (computableGtSucc s0))
                (computableGt_169 (computableGtSucc s0) s1 s2))) (Computable.const 2)
  exact base.comp (hn.pair (he.pair (hH.pair (ha.pair hb))))

theorem computableInProof_42 : ComputableCondition_69 := by
  intro C hC
  have q0 : Computable fun p : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ => p.1 := Computable.fst
  have q1Impl : Computable fun p : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ => p.2.1 := Computable.fst.comp Computable.snd
  have q2Impl : Computable fun p : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ => p.2.2.1 :=
    Computable.fst.comp (Computable.snd.comp Computable.snd)
  have q3Impl : Computable fun p : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ => p.2.2.2.1 :=
    Computable.fst.comp (Computable.snd.comp (Computable.snd.comp Computable.snd))
  have q4Impl : Computable fun p : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ => p.2.2.2.2.1 :=
    Computable.fst.comp
      (Computable.snd.comp (Computable.snd.comp (Computable.snd.comp Computable.snd)))
  have q5 : Computable fun p : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ => p.2.2.2.2.2 :=
    Computable.snd.comp
      (Computable.snd.comp (Computable.snd.comp (Computable.snd.comp Computable.snd)))
  exact computableGt_6
          (computableGt_291 hC q0 q1Impl q2Impl q4Impl
           (computableGt_6 (computableGt_5 (Computable.const 3) q5) (Computable.const 2)))
          (computableGt_7
           (computableGtSucc
            (computableGt_5
             (computableGt_5 (computableGt_5 (Computable.const 6) q0) (computableGtSucc q5))
             (computableGt_7 (Computable.const 4)
              (computableGt_5 q3Impl
               (computableGt_257 q0 q1Impl q2Impl q4Impl
                (computableGt_6 (computableGt_5 (Computable.const 3) q5) (Computable.const 2)))))))
           (computableGtSucc q4Impl))

end Corollaries.PowerFreeValues
