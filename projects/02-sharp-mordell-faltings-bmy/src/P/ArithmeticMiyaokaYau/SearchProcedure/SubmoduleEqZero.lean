import P.ArithmeticMiyaokaYau.SearchProcedure.ElimInlCondition
noncomputable section
namespace Arithmetic.EffectiveFormImpl.EncodablePureTheory
open Arithmetic.EffectiveFormImpl MvPolynomial SearchHeights Encodable
open scoped Classical

variable {G : ℕ → ℕ}

theorem submoduleGt_53 (L : PureMvPolynomialPrimrecEncodeData G) {Γ : EtaleCoordinates} (p : Γ.P → Prop) : submoduleInProof_43 Γ fun π _ => p π :=
  ⟨fun _ => G 0, .const _, fun π => ⟨fun _ => p π, L.pure _ _ 0, fun _ _ _ => Iff.rfl⟩⟩

theorem submoduleGt_101 (hG : lamInProof G) (L : PureMvPolynomialPrimrecEncodeData G) {Γ : EtaleCoordinates} {R : ∀ π, Γ.X π → Prop} (h : submoduleInProof_43 Γ R) :
    submoduleInProof_43 Γ fun π x => ¬R π x := by
  obtain ⟨c, hc, h⟩ := h
  refine ⟨fun π => G (c π), hG.comp hc, fun π => ?_⟩
  obtain ⟨R', d, e⟩ := h π
  exact ⟨fun y => ¬R' y, L.not _ _ _ d, fun x y r => not_congr (e x y r)⟩

theorem submoduleGt_48 (hG : lamInProof G) (L : PureMvPolynomialPrimrecEncodeData G) {Γ : EtaleCoordinates} {R S : ∀ π, Γ.X π → Prop} (h : submoduleInProof_43 Γ R) (h' : submoduleInProof_43 Γ S) :
    submoduleInProof_43 Γ fun π x => R π x ∧ S π x := by
  obtain ⟨c, hc, h⟩ := h
  obtain ⟨c', hc', h'⟩ := h'
  refine ⟨fun π => G (max (c π) (c' π) + 2), hG.comp ((hc.max hc').add (.const 2)), fun π => ?_⟩
  obtain ⟨R', d, e⟩ := h π
  obtain ⟨S', d', e'⟩ := h' π
  exact ⟨fun y => R' y ∧ S' y, addGt_43 L (arithmeticEffectiveForm_9 d (le_max_left _ _)) (arithmeticEffectiveForm_9 d' (le_max_right _ _)),
    fun x y r => and_congr (e x y r) (e' x y r)⟩

theorem submoduleGt_97 (hG : lamInProof G) (L : PureMvPolynomialPrimrecEncodeData G) {Γ : EtaleCoordinates} {R S : ∀ π, Γ.X π → Prop} (h : submoduleInProof_43 Γ R) (h' : submoduleInProof_43 Γ S) :
    submoduleInProof_43 Γ fun π x => R π x ∨ S π x :=
  (submoduleGt_101 hG L (submoduleGt_48 hG L (submoduleGt_101 hG L h) (submoduleGt_101 hG L h'))).congr fun _ _ => by tauto

theorem submoduleInProof_430 (hG : lamInProof G) (L : PureMvPolynomialPrimrecEncodeData G) {Γ : EtaleCoordinates} {R S : ∀ π, Γ.X π → Prop} (h : submoduleInProof_43 Γ R) (h' : submoduleInProof_43 Γ S) :
    submoduleInProof_43 Γ fun π x => R π x → S π x :=
  (submoduleGt_97 hG L (submoduleGt_101 hG L h) h').congr fun _ _ => by tauto

theorem submoduleIff_62 (hG : lamInProof G) (L : PureMvPolynomialPrimrecEncodeData G) {Γ : EtaleCoordinates} {R S : ∀ π, Γ.X π → Prop} (h : submoduleInProof_43 Γ R) (h' : submoduleInProof_43 Γ S) :
    submoduleInProof_43 Γ fun π x => R π x ↔ S π x :=
  (submoduleGt_48 hG L (submoduleInProof_430 hG L h h') (submoduleInProof_430 hG L h' h)).congr fun _ _ => by tauto

theorem submoduleGt_90 (hG : lamInProof G) (L : PureMvPolynomialPrimrecEncodeData G) {Γ : EtaleCoordinates} {J : Γ.P → Type} {R : ∀ π, Γ.X π → J π → Prop}
    (hJImpl : FormsNcardCondition J) (h : submoduleInProof_43 (Γ.comapDistinct J) fun p x => R p.1 x p.2) : submoduleInProof_43 Γ fun π x => ∀ j, R π x j := by
  obtain ⟨c, hc, h⟩ := h
  obtain ⟨c', hc', le⟩ := hc.iocLeB
  refine ⟨fun π => G (max (c' π) (Nat.card (J π))), hG.comp (hc'.max hJImpl.2), fun π => ?_⟩
  have := hJImpl.1 π
  choose R' d e using fun j : J π => h ⟨π, j⟩
  exact ⟨fun y => ∀ j, R' j y, L.all _ _ _ _ (le_max_right _ _) fun j =>
    arithmeticEffectiveForm_9 (d j) ((le π j).trans (le_max_left _ _)), fun x y r => forall_congr' fun j => e j x y r⟩

theorem submoduleGt_77 (hG : lamInProof G) (L : PureMvPolynomialPrimrecEncodeData G) {Γ : EtaleCoordinates} {J : Γ.P → Type} {R : ∀ π, Γ.X π → J π → Prop}
    (hJImpl : FormsNcardCondition J) (h : submoduleInProof_43 (Γ.comapDistinct J) fun p x => R p.1 x p.2) : submoduleInProof_43 Γ fun π x => ∃ j, R π x j :=
  (submoduleGt_101 hG L (submoduleGt_90 hG L hJImpl (submoduleGt_101 hG L h))).congr fun _ _ => not_forall_not.symm

theorem lamGt_26 {P : Type} [CardNatAbsCondition P] {n : P → ℕ} (hn : lamInProof n) :
    lamInProof fun p : (Σ π, Fin (n π + 1)) => p.2.val :=
  (hn.comp (lamInProof.matrixGt_2 lamInProof.id')).lamInProof_2 fun p => Nat.lt_succ_iff.mp p.2.isLt

theorem submoduleGt_84 (hG : lamInProof G) (L : PureMvPolynomialPrimrecEncodeData G) {Γ : EtaleCoordinates} {n : Γ.P → ℕ} {R : ∀ π, Γ.X π → ℕ → Prop} (hn : lamInProof n)
    (h : submoduleInProof_43 (Γ.comapDistinct fun π => Fin (n π + 1)) fun p x => R p.1 x p.2.val) : submoduleInProof_43 Γ fun π x => ∀ j ≤ n π, R π x j :=
  (submoduleGt_90 hG L (FormsNcardCondition.fin (hn.add (.const 1))) h).congr fun _ _ =>
    ⟨fun h j => h j.val (Nat.lt_succ_iff.mp j.isLt), fun h j hj => h ⟨j, Nat.lt_succ_of_le hj⟩⟩

theorem submoduleGt_71 (hG : lamInProof G) (L : PureMvPolynomialPrimrecEncodeData G) {Γ : EtaleCoordinates} {n : Γ.P → ℕ} {R : ∀ π, Γ.X π → ℕ → Prop} (hn : lamInProof n)
    (h : submoduleInProof_43 (Γ.comapDistinct fun π => Fin (n π + 1)) fun p x => R p.1 x p.2.val) : submoduleInProof_43 Γ fun π x => ∃ j ≤ n π, R π x j :=
  (submoduleGt_77 hG L (R := fun π x (j : Fin (n π + 1)) => R π x j.val) (FormsNcardCondition.fin (hn.add (.const 1))) h).congr fun _ _ =>
    ⟨fun ⟨j, hj, h⟩ => ⟨⟨j, Nat.lt_succ_of_le hj⟩, h⟩, fun ⟨j, hj⟩ => ⟨j.val, Nat.lt_succ_iff.mp j.isLt, hj⟩⟩

theorem submoduleGt_41 (hG : lamInProof G) (L : PureMvPolynomialPrimrecEncodeData G) {Γ : EtaleCoordinates} {Y : ∀ π, Γ.X π → Type 1} {W : Γ.P → Type}
    {r : ∀ π x, Y π x → (W π → ℂ) → Prop} {hh : ∀ π x a, ∃ y, r π x a y} {R : ∀ π x, Y π x → Prop}
    (h1 : submoduleInProof_43 (Γ.ackBound W) fun π x => ∃ a, r π x.1 a x.2) (h2 : submoduleInProof_43 (Γ.ext Y W r hh) fun π x => R π x.1 x.2) :
    submoduleInProof_43 Γ fun π x => ∃ a, R π x a := by
  obtain ⟨c, hc, h1⟩ := h1
  obtain ⟨d, hd, h2⟩ := h2
  refine ⟨fun π => G (G (max (c π) (d π) + 2)), hG.comp (hG.comp ((hc.max hd).add (.const 2))), fun π => ?_⟩
  obtain ⟨R1Impl, d1, e1⟩ := h1 π
  obtain ⟨R2Impl, d2, e2⟩ := h2 π
  refine ⟨fun y => ∃ w, R1Impl (Sum.elim y w) ∧ R2Impl (Sum.elim y w),
    L.ex _ _ _ _ (addGt_43 L (arithmeticEffectiveForm_9 d1 (le_max_left _ _)) (arithmeticEffectiveForm_9 d2 (le_max_right _ _))), fun x y hr => ?_⟩
  constructor
  · rintro ⟨a, ha⟩
    obtain ⟨w, hw⟩ := hh π x a
    exact ⟨w, (e1 (x, w) (Sum.elim y w) ⟨hr, rfl⟩).1 ⟨a, hw⟩, (e2 ⟨x, a⟩ (Sum.elim y w) ⟨hr, hw⟩).1 ha⟩
  · rintro ⟨w, hw1, hw2Impl⟩
    obtain ⟨a, ha⟩ := (e1 (x, w) (Sum.elim y w) ⟨hr, rfl⟩).2 hw1
    exact ⟨a, (e2 ⟨x, a⟩ (Sum.elim y w) ⟨hr, ha⟩).2 hw2Impl⟩

theorem submoduleGt_58 {Γ : EtaleCoordinates} {Y : ∀ π, Γ.X π → Type 1} {W : Γ.P → Type}
    {r : ∀ π x, Y π x → (W π → ℂ) → Prop} {hh : ∀ π x a, ∃ y, r π x a y} {R : ∀ π x, Y π x → Prop}
    {R' : ∀ π, Γ.X π → (W π → ℂ) → Prop} (h : submoduleInProof_43 (Γ.ackBound W) fun π x => R' π x.1 x.2)
    (e : ∀ π x a y, r π x a y → (R π x a ↔ R' π x y)) : submoduleInProof_43 (Γ.ext Y W r hh) fun π x => R π x.1 x.2 := by
  obtain ⟨c, hc, h⟩ := h
  refine ⟨c, hc, fun π => ?_⟩
  obtain ⟨R1Impl, d1, e1⟩ := h π
  exact ⟨R1Impl, d1, fun x y hr => (e π x.1 x.2 _ hr.2).trans (e1 (x.1, y ∘ Sum.inr) y ⟨hr.1, rfl⟩)⟩

theorem submoduleGt_57 (hG : lamInProof G) (L : PureMvPolynomialPrimrecEncodeData G) {Γ : EtaleCoordinates} {W : Γ.P → Type} {R : ∀ π, Γ.X π → (W π → ℂ) → Prop}
    (h : submoduleInProof_43 (Γ.ackBound W) fun π x => R π x.1 x.2) : submoduleInProof_43 Γ fun π x => ∃ a, R π x a := by
  obtain ⟨c, hc, h⟩ := h
  refine ⟨fun π => G (c π), hG.comp hc, fun π => ?_⟩
  obtain ⟨R', d, e⟩ := h π
  exact ⟨fun y => ∃ w, R' (Sum.elim y w), L.ex _ _ _ _ d, fun x y r =>
    ⟨fun ⟨a, ha⟩ => ⟨a, (e (x, a) (Sum.elim y a) ⟨r, rfl⟩).1 ha⟩,
      fun ⟨w, hw⟩ => ⟨w, (e (x, w) (Sum.elim y w) ⟨r, rfl⟩).2 hw⟩⟩⟩

theorem submoduleGt_82 (hG : lamInProof G) (L : PureMvPolynomialPrimrecEncodeData G) {Γ : EtaleCoordinates} {W : Γ.P → Type} {R : ∀ π, Γ.X π → (W π → ℂ) → Prop}
    (h : submoduleInProof_43 (Γ.ackBound W) fun π x => R π x.1 x.2) : submoduleInProof_43 Γ fun π x => ∀ a, R π x a :=
  (submoduleGt_101 hG L (submoduleGt_57 hG L (submoduleGt_101 hG L h))).congr fun _ _ => not_exists_not.symm

theorem ackBoundGt_2 (L : PureMvPolynomialPrimrecEncodeData G) {Γ : EtaleCoordinates} (W : Γ.P → Type) : ComapDistinctCondition (Γ.ackBound W) W fun _ x => x.2 :=
  ⟨fun _ => G (primrecInProof_2 (X true - X false : MvPolynomial Bool ℤ)), .const _, fun p =>
    ⟨fun y => y (.inr ()) = y (.inl (.inr p.2)), primrecMvPolynomial L _ _, fun _ _ r =>
      Eq.congr (congrFun r.2 ()) (congrFun r.1.2 p.2)⟩⟩

theorem ackBoundGt (L : PureMvPolynomialPrimrecEncodeData G) {Γ : EtaleCoordinates} : SubmoduleAckBoundCondition (Γ.ackBound fun _ => Unit) fun _ x => x.2 () :=
  (ackBoundGt_2 L (Γ := Γ) fun _ => Unit).denumerableIdentity (.reflImpl _) fun _ => ()

theorem submoduleGt_66 (hG : lamInProof G) (L : PureMvPolynomialPrimrecEncodeData G) {Γ : EtaleCoordinates} {R : ∀ π, Γ.X π → ℂ → Prop}
    (h : submoduleInProof_43 (Γ.ackBound fun _ => Unit) fun π x => R π x.1 (x.2 ())) : submoduleInProof_43 Γ fun π x => ∃ a, R π x a :=
  (submoduleGt_57 hG L h).congr fun _ _ => ⟨fun ⟨a, ha⟩ => ⟨fun _ => a, ha⟩, fun ⟨a, ha⟩ => ⟨a (), ha⟩⟩

theorem submoduleGt_80 (hG : lamInProof G) (L : PureMvPolynomialPrimrecEncodeData G) {Γ : EtaleCoordinates} {R : ∀ π, Γ.X π → ℂ → Prop}
    (h : submoduleInProof_43 (Γ.ackBound fun _ => Unit) fun π x => R π x.1 (x.2 ())) : submoduleInProof_43 Γ fun π x => ∀ a, R π x a :=
  (submoduleGt_101 hG L (submoduleGt_66 hG L (submoduleGt_101 hG L h))).congr fun _ _ => not_exists_not.symm

theorem submoduleEqZero_4 (hG : lamInProof G) (L : PureMvPolynomialPrimrecEncodeData G) {Γ : EtaleCoordinates} {W : Γ.P → Type} (p : ∀ π, MvPolynomial (W π) ℤ)
    (hp : lamInProof fun π => primrecInProof_2 (p π)) : submoduleInProof_43 (Γ.ackBound W) fun π x => aeval x.2 (p π) = 0 :=
  ⟨fun π => G (primrecInProof_2 (p π)), hG.comp hp, fun π =>
    ⟨_, (L.zero (W π) (p π) _ le_rfl).supportEqAlgebraMap Sum.inr, fun _ _ r =>
      Iff.of_eq (congrArg (fun z => aeval z (p π) = 0) r.2)⟩⟩

end Arithmetic.EffectiveFormImpl.EncodablePureTheory
