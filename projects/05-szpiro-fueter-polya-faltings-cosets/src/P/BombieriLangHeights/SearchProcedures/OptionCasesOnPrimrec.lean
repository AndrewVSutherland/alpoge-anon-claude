module

public import P.BombieriLangHeights.SearchProcedures.SearchProcedure

@[expose] public section

namespace Arithmetic.V.SchemeSetting

open Primrec

variable {α β γ σ : Type} [Primcodable α] [Primcodable β] [Primcodable γ] [Primcodable σ]

private lemma primrecGtAll {f : α → List β} {g : α → β → Bool} (hf : Primrec f) (hg : Primrec₂ g) :
    Primrec fun a => (f a).all (g a) :=
  (list_foldr (h := fun a p => g a p.1 && p.2) hf (const true)
    (Primrec.and.comp (hg.comp fst (fst.comp snd)) (snd.comp snd)).to₂).of_eq fun a => by
      induction f a <;> simp [*]

private lemma primrecGtAny {f : α → List β} {g : α → β → Bool} (hf : Primrec f) (hg : Primrec₂ g) :
    Primrec fun a => (f a).any (g a) :=
  (list_foldr (h := fun a p => g a p.1 || p.2) hf (const false)
    (Primrec.or.comp (hg.comp fst (fst.comp snd)) (snd.comp snd)).to₂).of_eq fun a => by
      induction f a <;> simp [*]

private lemma primrecGtCountP {f : α → List β} {g : α → β → Bool} (hf : Primrec f)
    (hg : Primrec₂ g) : Primrec fun a => (f a).countP (g a) :=
  (list_foldr (h := fun a p => bif g a p.1 then p.2 + 1 else p.2) hf (const 0)
    (Primrec.cond (hg.comp fst (fst.comp snd)) (succ.comp (snd.comp snd))
      (snd.comp snd)).to₂).of_eq fun a => by
      induction f a with
      | nil => simp
      | cons b l ih => cases h : g a b <;> simp [h, ← ih]

private lemma primrecGtFilter {f : α → List β} {g : α → β → Bool} (hf : Primrec f)
    (hg : Primrec₂ g) : Primrec fun a => (f a).filter (g a) :=
  (list_foldr (h := fun a p => bif g a p.1 then p.1 :: p.2 else p.2) hf (const [])
    (Primrec.cond (hg.comp fst (fst.comp snd)) (list_cons.comp (fst.comp snd) (snd.comp snd))
      (snd.comp snd)).to₂).of_eq fun a => by
      induction f a with
      | nil => simp
      | cons b l ih => cases h : g a b <;> simp [h, ← ih]

private lemma primrecIdentity_2 [BEq β] [LawfulBEq β] : Primrec₂ fun a b : β => a == b := by
  classical
  exact (Primrec.eq.decide (α := β)).of_eq fun a b => by
    cases h : (a == b) <;> simp_all

private lemma primrecGtCount [BEq β] [LawfulBEq β] :
    Primrec₂ fun (l : List β) b => l.count b :=
  by
  have h : Primrec fun p : List β × β => p.1.countP fun x => x == p.2 :=
    primrecGtCountP fst ((primrecIdentity_2 (β := β)).comp₂ Primrec₂.right (snd.comp₂ Primrec₂.left))
  exact Primrec₂.mk (h.of_eq fun p => List.count_eq_countP.symm)

private lemma primrecGtContains [BEq β] [LawfulBEq β] :
    Primrec₂ fun (l : List β) b => l.contains b :=
  by
  have h : Primrec fun p : List β × β => p.1.any fun x => p.2 == x :=
    primrecGtAny fst ((primrecIdentity_2 (β := β)).comp₂ (snd.comp₂ Primrec₂.left) Primrec₂.right)
  refine Primrec₂.mk (h.of_eq fun ⟨l, b⟩ => ?_)
  induction l with
  | nil => simp
  | cons x l ih => cases h : b == x <;> simp_all

private lemma primrecGtErase [BEq β] [LawfulBEq β] :
    Primrec₂ fun (l : List β) b => l.erase b := by
  have h : Primrec fun p : List β × β => p.1.foldr
      (fun x q => (x :: q.1, bif x == p.2 then q.1 else x :: q.2)) (([] : List β), ([] : List β)) :=
    list_foldr fst (const ([], []))
      (pair (list_cons.comp (fst.comp snd) (fst.comp (snd.comp snd)))
        (Primrec.cond (primrecIdentity_2.comp (fst.comp snd) (snd.comp fst)) (fst.comp (snd.comp snd))
          (list_cons.comp (fst.comp snd) (snd.comp (snd.comp snd))))).to₂
  refine Primrec₂.mk ((snd.comp h).of_eq fun p => ?_)
  obtain ⟨l, b⟩ := p
  suffices l.foldr (fun x q => (x :: q.1, bif x == b then q.1 else x :: q.2)) ([], []) =
      (l, l.erase b) by simp only [this]
  induction l with
  | nil => rfl
  | cons x l ih =>
    simp only [List.foldr_cons, ih, List.erase_cons]
    cases h : x == b <;> simp

private lemma primrecGtReplicate : Primrec₂ fun (n : ℕ) (b : β) => List.replicate n b :=
  Primrec₂.mk <| (list_map (list_range.comp fst) (snd.comp₂ Primrec₂.left)).of_eq fun p => by
    simp [List.map_const']

private lemma primrecGtZip [Inhabited β] [Inhabited γ] :
    Primrec₂ fun (l : List β) (m : List γ) => l.zip m := by
  have h : Primrec fun p : List β × List γ => (List.range (min p.1.length p.2.length)).map
      fun i => (p.1.getI i, p.2.getI i) :=
    list_map (list_range.comp (nat_min.comp (list_length.comp fst) (list_length.comp snd)))
      (pair (list_getI.comp (fst.comp fst) snd) (list_getI.comp (snd.comp fst) snd)).to₂
  refine Primrec₂.mk (h.of_eq fun p => ?_)
  apply List.ext_getElem
  · simp
  · intro n h1 h2
    simp only [List.length_map, List.length_range] at h1
    simp [List.getI_eq_getElem _ (lt_of_lt_of_le h1 (min_le_left _ _)),
      List.getI_eq_getElem _ (lt_of_lt_of_le h1 (min_le_right _ _))]

private lemma primrecGtZipIdx [Inhabited β] : Primrec fun l : List β => l.zipIdx :=
  (primrecGtZip.comp Primrec.id (list_range.comp list_length)).of_eq fun l => by
    simp [List.zipIdx_eq_zip_range', List.range_eq_range']

private lemma primrecGtZipWith_2 [Inhabited β] [Inhabited γ] {f : α → List β} {g : α → List γ}
    {h : α → β → γ → σ} (hf : Primrec f) (hg : Primrec g)
    (hh : Primrec₂ fun a (p : β × γ) => h a p.1 p.2) :
    Primrec fun a => List.zipWith (h a) (f a) (g a) :=
  (list_map (primrecGtZip.comp hf hg) hh).of_eq fun a => by
    generalize f a = l
    generalize g a = m
    induction l generalizing m with
    | nil => simp
    | cons x l ih => cases m <;> simp [ih]

private lemma primrecGtSections : Primrec fun L : List (List β) => L.sections :=
  (list_foldr (h := fun _ p => p.2.flatMap fun s => p.1.map fun b => b :: s) Primrec.id
    (const [[]]) (list_flatMap (snd.comp snd) (list_map (fst.comp (snd.comp fst))
      (list_cons.comp₂ Primrec₂.right (snd.comp₂ Primrec₂.left))).to₂).to₂).of_eq fun L => by
    induction L with
    | nil => rfl
    | cons l L ih => simp only [id] at ih ⊢; simp_all [List.sections]

private lemma primrecGtIsPerm : Primrec₂ fun l m : List ℕ => l.isPerm m := by
  have h : Primrec₂ fun l m : List ℕ => (l ++ m).all fun x => l.count x == m.count x :=
    primrecGtAll (list_append.comp fst snd) (primrecIdentity_2.comp₂
      (primrecGtCount.comp₂ (fst.comp₂ Primrec₂.left) Primrec₂.right)
      (primrecGtCount.comp₂ (snd.comp₂ Primrec₂.left) Primrec₂.right))
  refine h.of_eq fun l m => ?_
  rw [Bool.eq_iff_iff, List.isPerm_iff, List.perm_iff_count]
  simp only [List.all_eq_true, beq_iff_eq]
  constructor
  · intro H a
    by_cases ha : a ∈ l ++ m
    · exact H a ha
    · simp only [List.mem_append, not_or] at ha
      rw [List.count_eq_zero_of_not_mem ha.1, List.count_eq_zero_of_not_mem ha.2]
  · exact fun H a _ => H a


private lemma primrecGtXor :
    Primrec₂ fun m m' : Bool × List ℕ => (xor m.1 m'.1, m.2 ++ m'.2) :=
  Primrec₂.mk <| pair ((dom_bool₂ xor).comp (fst.comp fst) (fst.comp snd))
    (list_append.comp (snd.comp fst) (snd.comp snd))

private lemma primrecSearchProcedure_3 : Primrec₂ SearchProcedure.intermediateFieldGt := by
  have h : Primrec fun p : SearchProcedure × SearchProcedure => p.1 ++ p.2.map fun m => (!m.1, m.2) :=
    list_append.comp fst (list_map snd (pair (Primrec.not.comp (fst.comp snd))
      (snd.comp snd)).to₂)
  exact Primrec₂.mk (h.of_eq fun _ => rfl)

private lemma primrecSearchProcedure : Primrec₂ SearchProcedure.mul := by
  have h : Primrec fun p : SearchProcedure × SearchProcedure =>
      p.1.flatMap fun m => p.2.map fun m' => (xor m.1 m'.1, m.2 ++ m'.2) :=
    list_flatMap fst (list_map (snd.comp fst) (primrecGtXor.comp (snd.comp fst) snd).to₂).to₂
  exact Primrec₂.mk (h.of_eq fun _ => rfl)

private lemma primrecSearchProcedure_2 : Primrec₂ SearchProcedure.tendstoBound := by
  have h : Primrec fun x : ℕ × SearchProcedure =>
      x.2.flatMap fun m => List.replicate (m.2.count x.1) (m.1, m.2.erase x.1) :=
    list_flatMap snd (primrecGtReplicate.comp (primrecGtCount.comp (snd.comp snd) (fst.comp fst))
      (pair (fst.comp snd) (primrecGtErase.comp (snd.comp snd) (fst.comp fst)))).to₂
  exact Primrec₂.mk (h.of_eq fun _ => rfl)

private lemma primrecGtZipWith : Primrec₂ SearchProcedure.inlIdentity_2 := by
  have h : Primrec fun x : List SearchProcedure × List SearchProcedure => (List.zipWith SearchProcedure.mul x.1 x.2).flatten :=
    list_flatten.comp (primrecGtZipWith_2 (h := fun _ => SearchProcedure.mul) fst snd
      (primrecSearchProcedure.comp (fst.comp snd) (snd.comp snd)).to₂)
  exact Primrec₂.mk (h.of_eq fun _ => rfl)

private lemma primrecSearchProcedure_4 : Primrec SearchProcedure.allCountP := by
  have h : Primrec fun p : SearchProcedure => p.all fun m =>
      p.countP (fun m' => m'.1 && m'.2.isPerm m.2) == p.countP fun m' => !m'.1 && m'.2.isPerm m.2 :=
    primrecGtAll .id (primrecIdentity_2.comp
      (primrecGtCountP fst (Primrec.and.comp (fst.comp snd)
        (primrecGtIsPerm.comp (snd.comp snd) (snd.comp (snd.comp fst)))).to₂)
      (primrecGtCountP fst (Primrec.and.comp (Primrec.not.comp (fst.comp snd))
        (primrecGtIsPerm.comp (snd.comp snd) (snd.comp (snd.comp fst)))).to₂)).to₂
  exact h.of_eq fun _ => rfl

private lemma primrecGtAllContains : Primrec fun x : ℕ × List ℕ × SearchProcedure => x.2.2.allContains x.1 x.2.1 := by
  have h : Primrec fun x : ℕ × List ℕ × SearchProcedure =>
      x.2.2.all fun m => m.2.all fun i => decide (i < x.1) || x.2.1.contains i :=
    primrecGtAll (snd.comp snd) (primrecGtAll (snd.comp snd) (Primrec.or.comp
      (nat_lt.decide.comp snd (fst.comp (fst.comp fst)))
      (primrecGtContains.comp (fst.comp (snd.comp (fst.comp fst))) snd)).to₂).to₂
  exact h.of_eq fun _ => rfl

private lemma primrecSearchProcedure_6 : Primrec₂ SearchProcedure.allContainsSearchProcedure := by
  have h : Primrec fun x : ℕ × SearchProcedure => x.2.allContains x.1 [] && !x.2.allCountP :=
    Primrec.and.comp (primrecGtAllContains.comp (pair fst (pair (const []) snd)))
      (Primrec.not.comp (primrecSearchProcedure_4.comp snd))
  exact Primrec₂.mk (h.of_eq fun _ => rfl)

private lemma primrecSearchProcedure_9 : Primrec₂ SearchProcedure.orderEqLeadingCoeff := by
  have h : Primrec fun x : ℕ × List SearchProcedure => (false, List.replicate x.2.length x.1) ::
      x.2.zipIdx.flatMap fun c => c.1.map fun m =>
        (m.1, m.2.filter (fun i => decide (i < x.1)) ++ List.replicate c.2 x.1) :=
    list_cons.comp (pair (const false) (primrecGtReplicate.comp (list_length.comp snd) fst))
      (list_flatMap (primrecGtZipIdx.comp snd) (list_map (fst.comp snd) (pair (fst.comp snd)
        (list_append.comp
          (primrecGtFilter (snd.comp snd)
            (nat_lt.decide.comp snd (fst.comp (fst.comp (fst.comp fst)))).to₂)
          (primrecGtReplicate.comp (snd.comp (snd.comp fst)) (fst.comp (fst.comp fst))))).to₂).to₂)
  exact Primrec₂.mk (h.of_eq fun _ => rfl)

private instance instPrimcodable_4 : Primcodable SearchProcedureCarrier_3 := inferInstance

private instance instPrimcodable_3 : Primcodable SearchProcedureCarrier_2 := inferInstance

private lemma primrecInProof_26 : Primrec SearchProcedureCarrier_3.rangeEqTop :=
  (list_append.comp fst (fst.comp snd)).of_eq fun _ => rfl

private lemma primrecGt_26 : Primrec fun x : SearchProcedureCarrier_3 × ℕ × ℕ => x.1.cNePolynomial x.2.1 x.2.2 := by
  have idealSpan : Primrec fun x : SearchProcedureCarrier_3 × ℕ × ℕ => x.1.2.1 := fst.comp (snd.comp fst)
  have valuationLtOne_3 : Primrec fun x : SearchProcedureCarrier_3 × ℕ × ℕ => x.1.2.2.1 := fst.comp (snd.comp (snd.comp fst))
  have pj : Primrec fun x : SearchProcedureCarrier_3 × ℕ × ℕ => x.1.2.2.2.1 :=
    fst.comp (snd.comp (snd.comp (snd.comp fst)))
  have pt : Primrec fun x : SearchProcedureCarrier_3 × ℕ × ℕ => x.1.2.2.2.2 :=
    snd.comp (snd.comp (snd.comp (snd.comp fst)))
  have subringInProof_22 : Primrec fun x : SearchProcedureCarrier_3 × ℕ × ℕ => x.1.rangeEqTop := primrecInProof_26.comp fst
  have pa : Primrec fun x : SearchProcedureCarrier_3 × ℕ × ℕ => x.2.1 := fst.comp snd
  have filterIdentity : Primrec fun x : SearchProcedureCarrier_3 × ℕ × ℕ => x.2.2 := snd.comp snd
  have c1 : Primrec fun x : SearchProcedureCarrier_3 × ℕ × ℕ => x.1.1.length + x.2.1 == x.2.2 :=
    primrecIdentity_2.comp (nat_add.comp (list_length.comp (fst.comp fst)) pa) filterIdentity
  have c2 : Primrec fun x : SearchProcedureCarrier_3 × ℕ × ℕ => x.1.2.2.1.length == x.1.2.1.length :=
    primrecIdentity_2.comp (list_length.comp valuationLtOne_3) (list_length.comp idealSpan)
  have c3Impl : Primrec fun x : SearchProcedureCarrier_3 × ℕ × ℕ => x.1.2.2.2.1.length == x.1.2.1.length :=
    primrecIdentity_2.comp (list_length.comp pj) (list_length.comp idealSpan)
  have ofNatCond : Primrec fun x : SearchProcedureCarrier_3 × ℕ × ℕ => x.1.2.2.2.2.length == x.2.2 + 1 :=
    primrecIdentity_2.comp (list_length.comp pt) (succ.comp filterIdentity)
  have ofNatCond_2 : Primrec fun x : SearchProcedureCarrier_3 × ℕ × ℕ =>
      x.1.rangeEqTop.all fun i => decide (x.2.2 < i) && x.1.rangeEqTop.count i == 1 :=
    primrecGtAll subringInProof_22 (Primrec.and.comp (nat_lt.decide.comp (filterIdentity.comp fst) snd)
      (primrecIdentity_2.comp (primrecGtCount.comp (subringInProof_22.comp fst) snd) (const 1))).to₂
  have dvdRflAlg : Primrec fun x : SearchProcedureCarrier_3 × ℕ × ℕ => x.1.2.2.1.all (SearchProcedure.allContains x.2.1 x.1.rangeEqTop) :=
    primrecGtAll valuationLtOne_3 (primrecGtAllContains.comp (pair (pa.comp fst) (pair (subringInProof_22.comp fst) snd))).to₂
  have dvdRflMk : Primrec fun x : SearchProcedureCarrier_3 × ℕ × ℕ =>
      x.1.2.2.2.1.all fun c => c.all (SearchProcedure.allContains x.2.1 x.1.rangeEqTop) :=
    primrecGtAll pj (primrecGtAll snd (primrecGtAllContains.comp
      (pair (pa.comp (fst.comp fst)) (pair (subringInProof_22.comp (fst.comp fst)) snd))).to₂).to₂
  have htFinrankBound : Primrec fun x : SearchProcedureCarrier_3 × ℕ × ℕ => x.1.2.2.2.2.all fun t =>
      x.1.rangeEqTop.contains t.1 && x.1.rangeEqTop.contains t.2.1 && x.1.rangeEqTop.contains t.2.2 :=
    primrecGtAll pt (Primrec.and.comp (Primrec.and.comp
      (primrecGtContains.comp (subringInProof_22.comp fst) (fst.comp snd))
      (primrecGtContains.comp (subringInProof_22.comp fst) (fst.comp (snd.comp snd))))
      (primrecGtContains.comp (subringInProof_22.comp fst) (snd.comp (snd.comp snd)))).to₂
  exact (Primrec.and.comp (Primrec.and.comp (Primrec.and.comp (Primrec.and.comp
    (Primrec.and.comp (Primrec.and.comp (Primrec.and.comp c1 c2) c3Impl) ofNatCond) ofNatCond_2) dvdRflAlg) dvdRflMk) htFinrankBound).of_eq
    fun _ => rfl

private lemma primrecSearchProcedure_7 : Primrec SearchProcedureCarrier_3.searchProcedure_2 := by
  have idealSpan : Primrec fun C : SearchProcedureCarrier_3 => C.2.1 := fst.comp snd
  have valuationLtOne_3 : Primrec fun C : SearchProcedureCarrier_3 => C.2.2.1 := fst.comp (snd.comp snd)
  have pj : Primrec fun C : SearchProcedureCarrier_3 => C.2.2.2.1 := fst.comp (snd.comp (snd.comp snd))
  have pt : Primrec fun C : SearchProcedureCarrier_3 => C.2.2.2.2 := snd.comp (snd.comp (snd.comp snd))
  have hA : Primrec fun C : SearchProcedureCarrier_3 =>
      C.rangeEqTop.map fun i => ([(false, [i, i + 1]), (true, [])] : SearchProcedure) :=
    list_map primrecInProof_26 (list_cons.comp (pair (const false)
      (list_cons.comp snd (list_cons.comp (succ.comp snd) (const []))))
      (const [(true, [])])).to₂
  have hD : Primrec fun C : SearchProcedureCarrier_3 =>
      C.2.2.1.zipIdx.flatMap fun r => C.2.2.2.1.zipIdx.map fun c =>
        (SearchProcedure.inlIdentity_2 (C.2.1.map fun l => r.1.tendstoBound l) c.1).intermediateFieldGt
          (if r.2 = c.2 then [(false, [])] else []) :=
    list_flatMap (primrecGtZipIdx.comp valuationLtOne_3) (list_map (primrecGtZipIdx.comp (pj.comp fst))
      (primrecSearchProcedure_3.comp
        (primrecGtZipWith.comp (list_map (idealSpan.comp (fst.comp fst))
          (primrecSearchProcedure_2.comp snd (fst.comp (snd.comp (fst.comp fst)))).to₂) (fst.comp snd))
        (Primrec.ite (Primrec.eq.comp (snd.comp (snd.comp fst)) (snd.comp snd))
          (const [(false, [])]) (const []))).to₂).to₂
  have hE : Primrec fun C : SearchProcedureCarrier_3 => C.2.2.2.2.zipIdx.map fun t =>
      ([(false, [t.1.2.1, t.2]), (true, [t.1.1]), (false, [t.1.2.2])] : SearchProcedure) :=
    list_map (primrecGtZipIdx.comp pt) (list_cons.comp
      (pair (const false) (list_cons.comp (fst.comp (snd.comp (fst.comp snd)))
        (list_cons.comp (snd.comp snd) (const []))))
      (list_cons.comp (pair (const true) (list_cons.comp (fst.comp (fst.comp snd)) (const [])))
        (list_cons.comp (pair (const false)
          (list_cons.comp (snd.comp (snd.comp (fst.comp snd))) (const []))) (const [])))).to₂
  exact (list_append.comp (list_append.comp (list_append.comp hA valuationLtOne_3) hD) hE).of_eq fun _ => rfl

private lemma primrecGtEquations : Primrec fun x : SearchProcedureCarrier_2 × ℕ => x.1.equations x.2 := by
  have h : Primrec fun x : SearchProcedureCarrier_2 × ℕ => x.1.1 :: x.1.2.1.zipIdx.map fun d =>
      (d.1.1.mul [(false, [x.2 + 1 + d.2])]).intermediateFieldGt d.1.2 :=
    list_cons.comp (fst.comp fst) (list_map (primrecGtZipIdx.comp (fst.comp (snd.comp fst)))
      (primrecSearchProcedure_3.comp (primrecSearchProcedure.comp (fst.comp (fst.comp snd))
        (list_cons.comp (pair (const false) (list_cons.comp
          (nat_add.comp (succ.comp (snd.comp fst)) (snd.comp snd)) (const []))) (const [])))
        (snd.comp (fst.comp snd))).to₂)
  exact h.of_eq fun _ => rfl

private lemma primrecZMod : Primrec SearchProcedureCarrier_2.zMod_104 := by
  have h : Primrec fun P : SearchProcedureCarrier_2 => (P.2.2.1.map fun C => C.rangeEqTop.map (· + 1)).sections :=
    primrecGtSections.comp (list_map (fst.comp (snd.comp snd))
      (list_map (primrecInProof_26.comp snd) (succ.comp snd).to₂).to₂)
  exact h.of_eq fun _ => rfl

private lemma primrecSearchProcedure_5 : Primrec SearchProcedureCarrier_2.searchProcedure_2 := by
  have h : Primrec fun P : SearchProcedureCarrier_2 => P.2.2.1.flatMap SearchProcedureCarrier_3.searchProcedure_2 ++
      P.2.2.2.1.map fun c => c.1.intermediateFieldGt c.2 :=
    list_append.comp (list_flatMap (fst.comp (snd.comp snd)) (primrecSearchProcedure_7.comp snd).to₂)
      (list_map (fst.comp (snd.comp (snd.comp snd)))
        (primrecSearchProcedure_3.comp (fst.comp snd) (snd.comp snd)).to₂)
  exact h.of_eq fun _ => rfl

private lemma primrecGtCheck : Primrec fun x : SearchProcedureCarrier_2 × ℕ × ℕ => x.1.check x.2.1 x.2.2 := by
  have pa : Primrec fun x : SearchProcedureCarrier_2 × ℕ × ℕ => x.2.1 := fst.comp snd
  have filterIdentity : Primrec fun x : SearchProcedureCarrier_2 × ℕ × ℕ => x.2.2 := snd.comp snd
  have pE : Primrec fun x : SearchProcedureCarrier_2 × ℕ × ℕ => x.1.2.2.2.1 :=
    fst.comp (snd.comp (snd.comp (snd.comp fst)))
  have hPowEqDvdPowSelf : Primrec fun x : SearchProcedureCarrier_2 × ℕ × ℕ => x.1.2.2.2.2 :=
    snd.comp (snd.comp (snd.comp (snd.comp fst)))
  have toKInProof : Primrec fun x : SearchProcedureCarrier_2 × ℕ × ℕ => x.1.zMod_104 := primrecZMod.comp fst
  have lieInProof_7 : Primrec fun x : SearchProcedureCarrier_2 × ℕ × ℕ => x.1.searchProcedure_2 := primrecSearchProcedure_5.comp fst
  have d1 : Primrec fun x : SearchProcedureCarrier_2 × ℕ × ℕ => x.1.1.allContains (x.2.2 + 1) [] :=
    primrecGtAllContains.comp (pair (succ.comp filterIdentity) (pair (const []) (fst.comp fst)))
  have d2 : Primrec fun x : SearchProcedureCarrier_2 × ℕ × ℕ =>
      x.1.2.1.all fun d => d.1.allContainsSearchProcedure x.2.2 && d.2.allContains (x.2.2 + 1) [] :=
    primrecGtAll (fst.comp (snd.comp fst)) (Primrec.and.comp
      (primrecSearchProcedure_6.comp (filterIdentity.comp fst) (fst.comp snd))
      (primrecGtAllContains.comp (pair (succ.comp (filterIdentity.comp fst)) (pair (const []) (snd.comp snd))))).to₂
  have d3 : Primrec fun x : SearchProcedureCarrier_2 × ℕ × ℕ => x.1.2.2.1.all (·.cNePolynomial x.2.1 x.2.2) :=
    primrecGtAll (fst.comp (snd.comp (snd.comp fst)))
      (primrecGt_26.comp (pair snd (pair (pa.comp fst) (filterIdentity.comp fst)))).to₂
  have mulLePow : Primrec fun x : SearchProcedureCarrier_2 × ℕ × ℕ => x.1.2.2.2.1.length == x.1.zMod_104.length :=
    primrecIdentity_2.comp (list_length.comp pE) (list_length.comp toKInProof)
  have valuationIdentity_8 : Primrec fun x : SearchProcedureCarrier_2 × ℕ × ℕ => (x.1.2.2.2.1.zip x.1.zMod_104).all fun c =>
      c.1.1.allContainsSearchProcedure x.2.1 && c.1.2.allContains x.2.1 c.2 && c.1.2.all fun m => m.2.any (x.2.1 ≤ ·) :=
    primrecGtAll (primrecGtZip.comp pE toKInProof) (Primrec.and.comp (Primrec.and.comp
      (primrecSearchProcedure_6.comp (pa.comp fst) (fst.comp (fst.comp snd)))
      (primrecGtAllContains.comp (pair (pa.comp fst) (pair (snd.comp snd) (snd.comp (fst.comp snd))))))
      (primrecGtAll (snd.comp (fst.comp snd)) (primrecGtAny (snd.comp snd)
        (nat_le.decide.comp (pa.comp (fst.comp (fst.comp fst))) snd).to₂).to₂)).to₂
  have valueEqZero_18 : Primrec fun x : SearchProcedureCarrier_2 × ℕ × ℕ => x.1.2.2.2.2.length == x.1.searchProcedure_2.length :=
    primrecIdentity_2.comp (list_length.comp hPowEqDvdPowSelf) (list_length.comp lieInProof_7)
  have hPrimrecGtZip : Primrec fun x : SearchProcedureCarrier_2 × ℕ × ℕ => (x.1.2.2.2.2.zip x.1.searchProcedure_2).all fun q =>
      q.1.1.allContainsSearchProcedure x.2.2 &&
        ((q.1.1.mul q.2).intermediateFieldGt (SearchProcedure.inlIdentity_2 q.1.2 (x.1.equations x.2.2))).allCountP :=
    primrecGtAll (primrecGtZip.comp hPowEqDvdPowSelf lieInProof_7) (Primrec.and.comp
      (primrecSearchProcedure_6.comp (filterIdentity.comp fst) (fst.comp (fst.comp snd)))
      (primrecSearchProcedure_4.comp (primrecSearchProcedure_3.comp (primrecSearchProcedure.comp (fst.comp (fst.comp snd))
        (snd.comp snd)) (primrecGtZipWith.comp (snd.comp (fst.comp snd))
          (primrecGtEquations.comp (pair (fst.comp fst) (filterIdentity.comp fst))))))).to₂
  exact (Primrec.and.comp (Primrec.and.comp (Primrec.and.comp (Primrec.and.comp
    (Primrec.and.comp (Primrec.and.comp d1 d2) d3) mulLePow) valuationIdentity_8) valueEqZero_18) hPrimrecGtZip).of_eq fun _ => rfl

private lemma primrecInProof_74 : Primrec₂ searchProcedureFoldr := by
  have p1 : Primrec fun x : (ℕ × ℕ × List SearchProcedure) × List SearchProcedureCarrier_2 => x.1.1 := fst.comp fst
  have filterIdentity : Primrec fun x : (ℕ × ℕ × List SearchProcedure) × List SearchProcedureCarrier_2 => x.1.1 + x.1.2.1 :=
    nat_add.comp p1 (fst.comp (snd.comp fst))
  have h : Primrec fun x : (ℕ × ℕ × List SearchProcedure) × List SearchProcedureCarrier_2 =>
      ((SearchProcedure.orderEqLeadingCoeff (x.1.1 + x.1.2.1) x.1.2.2).intermediateFieldGt
        (x.2.foldr (fun P q => P.1.mul q) [(false, [])])).allCountP &&
        x.2.all (·.check x.1.1 (x.1.1 + x.1.2.1)) :=
    Primrec.and.comp (primrecSearchProcedure_4.comp (primrecSearchProcedure_3.comp
      (primrecSearchProcedure_9.comp filterIdentity (snd.comp (snd.comp fst)))
      (list_foldr snd (const [(false, [])])
        (primrecSearchProcedure.comp (fst.comp (fst.comp snd)) (snd.comp snd)).to₂)))
      (primrecGtAll snd (primrecGtCheck.comp (pair snd (pair (p1.comp fst) (filterIdentity.comp fst)))).to₂)
  exact Primrec₂.mk (h.of_eq fun _ => rfl)

theorem optionCasesOnPrimrec : PrimrecComputableCondition := by
  have h := option_casesOn (Primrec.decode (α := ℕ × ℕ × List SearchProcedure) |>.comp fst) (const true)
    (option_casesOn (Primrec.decode₂ (α := List SearchProcedureCarrier_2) |>.comp (snd.comp fst)) (const false)
      (primrecInProof_74.comp (snd.comp fst) snd).to₂).to₂
  refine Primrec₂.mk (h.of_eq fun x => ?_)
  unfold decodeSearchProcedure
  dsimp only
  cases (Encodable.decode x.1 : Option (ℕ × ℕ × List SearchProcedure)) <;>
    cases Encodable.decode₂ (List SearchProcedureCarrier_2) x.2 <;> rfl

end Arithmetic.V.SchemeSetting
