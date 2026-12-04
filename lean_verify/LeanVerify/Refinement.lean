import LeanVerify.Correctness
namespace LeanVerify
def pollxInit : ContractState :=
  { owner := 1, pendingOwner := 2, locked := 1, totalSupply := 0, senderBalance := 0 }
example : (pollxMint pollxInit 2 (2 * pollxUnitCostWei)).isSome = true := by decide
example : pollxMint { pollxInit with locked := 2 } 1 pollxUnitCostWei = none := by decide
example : pollxAcceptOwner pollxInit 0 = none := by decide
end LeanVerify
