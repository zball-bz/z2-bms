import Z2BM4.Source.Foundation.BMS.Reference

namespace TR0.Five

open YesMetaZFC.BMS

def group (k : Nat) : BMSArray :=
  [List.replicate (k+3) 1, 2 :: List.replicate (k+2) 1, 3 :: 1 :: List.replicate (k+1) 0]

def target (k : Nat) : BMSArray :=
  List.replicate (k+3) 0 :: group k ++ [2 :: List.replicate (k+2) 0]

def series (k m : Nat) : BMSArray :=
  List.replicate (k+3) 0 :: (List.replicate (m+1) (group k)).flatten

end TR0.Five
