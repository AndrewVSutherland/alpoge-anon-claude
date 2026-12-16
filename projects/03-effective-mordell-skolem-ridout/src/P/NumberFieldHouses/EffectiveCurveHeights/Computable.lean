import P.NumberFieldHouses.EffectiveCurveHeights.BlockSizeComputableCondition

namespace Arithmetic.D

section
variable {α : Type} [Primcodable α]

theorem computableGt_148 {a N d : α → ℕ} (ha : Computable a) (hN : Computable N) (hd : Computable d) :
    Computable fun x => primeWittVector (a x) (N x) (d x) := by
  have hN1 : Computable fun x => N x - 1 := Primrec.nat_sub.to_comp.comp hN (computableGtC 1)
  have hT : Computable fun x => submoduleInProof_26 (a x) (N x) := by
    unfold submoduleInProof_26
    exact coeffMemW (coeffMemW (computableGtC 8) ha) (computableGtPow hN (computableGtC 2))
  have hn0Impl : Computable fun x => algebraMapNeZero (a x) (N x) := by
    unfold algebraMapNeZero
    exact coeffIdentity (coeffMemW hT (coeffIdentity (coeffMemW ha hN) (computableGtC 2))) (coeffMemW (coeffMemW (computableGtC 2) ha) hN1)
  have hP : Computable fun x => primeWittVector_2 (a x) (N x) := by
    unfold primeWittVector_2
    exact coeffIdentity (coeffIdentity hn0Impl (coeffMemW (coeffMemW (computableGtC 100) (computableGtPow ha (computableGtC 2))) (computableGtPow hN (computableGtC 4)))) (computableGtC 5)
  unfold primeWittVector
  exact coeffMemW (coeffMemW (computableGtC 2) (coeffIdentity hd (computableGtC 1))) hP

theorem computableGtBlockSize {B blockSizeImpl : ℕ → ℕ} {continuousGtFderiv : ℕ → ℕ → ℕ → ℕ} (hB : Computable B) (hO : Computable blockSizeImpl)
    (hComputableGt : Computable (fun q : ℕ × ℕ × ℕ => continuousGtFderiv q.1 q.2.1 q.2.2))
    {a N d : α → ℕ} (ha : Computable a) (hN : Computable N) (hd : Computable d) :
    Computable fun x => MvPolynomialTotalDegreeCondition_5 B blockSizeImpl continuousGtFderiv (a x) (N x) (d x) := by
  have hs : Computable fun x => blockSizeImpl (primeWittVector (a x) (N x) (d x)) := hO.comp (computableGt_148 ha hN hd)
  have hb : Computable fun x => B (blockSizeImpl (primeWittVector (a x) (N x) (d x))) := hB.comp hs
  have hc : Computable fun x => continuousGtFderiv (a x) (N x) (d x) := hComputableGt.comp (ha.pair (hN.pair hd))
  unfold MvPolynomialTotalDegreeCondition_5
  exact coeffMemW hc (coeffIdentity (coeffIdentity hb (coeffMemW (coeffIdentity hb (computableGtC 1)) hs)) (computableGtC 1))

end

theorem computableInProof_49 : BlockSizeComputableCondition_2 := fun _ _ _ hB hO hComputableGt =>
  computableGtBlockSize hB hO hComputableGt Computable.fst (Computable.fst.comp Computable.snd) (Computable.snd.comp Computable.snd)

end Arithmetic.D
