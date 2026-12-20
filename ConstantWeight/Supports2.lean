module

public import ConstantWeight.Reduction

/-! # Support prefixes, part 2 -/

@[expose] public section
set_option Elab.async false

section
set_option genInjectivity false
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 16384
namespace Prism.Frontier
theorem n03500 : Solved ⟨4,0x12110907,7,0x1000101160001011601100000⟩ :=
  smaller 0x1320 0x6534210 2 (by decide +kernel)
theorem n03501 : Solved ⟨4,0x14110907,7,0x1000101160001011601000000⟩ :=
  smaller 0x1320 0x6534210 2 (by decide +kernel)
theorem n03504 : Solved ⟨6,0x222118110907,5,0x1000101160001011000000000⟩ :=
  smaller 0x325410 0x6453210 3 (by decide +kernel)
theorem n03505 : Solved ⟨6,0x242118110907,5,0x1000101160001010000000000⟩ :=
  smaller 0x325410 0x6453210 3 (by decide +kernel)
theorem n03508 : Solved ⟨8,0x4130282118110907,3,0x1000101140000000000000000⟩ :=
  overfull 0 (by decide +kernel)
theorem n03510 : Solved ⟨9,0x444230282118110907,2,0x1000101000000000000000000⟩ :=
  smaller 0x654321870 0x5436201 2 (by decide +kernel)
theorem n03513 : Solved ⟨11,0x6050484230282118110907,0,0x0⟩ :=
  identify 972 0xfedcb73692581a40 0x2143560 (by decide +kernel)
theorem n03512 : Solved ⟨10,0x50484230282118110907,1,0x1000000000000000000000000⟩ :=
  fork (s:=⟨10,0x50484230282118110907,1,0x1000000000000000000000000⟩) (includeChild 96 n03513 (noneLeft _)) (by decide +kernel)
theorem n03514 : Solved ⟨10,0x60484230282118110907,1,0x0⟩ :=
  smaller 0x9876325410 0x6453210 9 (by decide +kernel)
theorem n03511 : Solved ⟨9,0x484230282118110907,2,0x1000100000000000000000000⟩ :=
  fork (s:=⟨9,0x484230282118110907,2,0x1000100000000000000000000⟩) (includeChild 80 n03512 (includeChild 96 n03514 (noneLeft _))) (by decide +kernel)
theorem n03515 : Solved ⟨9,0x504230282118110907,2,0x1000000000000000000000000⟩ :=
  smaller 0x875643120 0x6534210 8 (by decide +kernel)
theorem n03516 : Solved ⟨9,0x604230282118110907,2,0x0⟩ :=
  smaller 0x876325410 0x6453210 8 (by decide +kernel)
theorem n03509 : Solved ⟨8,0x4230282118110907,3,0x1000101100000000000000000⟩ :=
  fork (s:=⟨8,0x4230282118110907,3,0x1000101100000000000000000⟩) (includeChild 68 n03510 (includeChild 72 n03511 (includeChild 80 n03515 (includeChild 96 n03516 (noneLeft _))))) (by decide +kernel)
theorem n03517 : Solved ⟨8,0x4430282118110907,3,0x1000101000000000000000000⟩ :=
  smaller 0x76543210 0x6543120 7 (by decide +kernel)
theorem n03520 : Solved ⟨10,0x60504830282118110907,1,0x0⟩ :=
  fork (s:=⟨10,0x60504830282118110907,1,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n03519 : Solved ⟨9,0x504830282118110907,2,0x1000000000000000000000000⟩ :=
  fork (s:=⟨9,0x504830282118110907,2,0x1000000000000000000000000⟩) (includeChild 96 n03520 (noneLeft _)) (by decide +kernel)
theorem n03521 : Solved ⟨9,0x604830282118110907,2,0x0⟩ :=
  smaller 0x876325410 0x6453210 8 (by decide +kernel)
theorem n03518 : Solved ⟨8,0x4830282118110907,3,0x1000100000000000000000000⟩ :=
  fork (s:=⟨8,0x4830282118110907,3,0x1000100000000000000000000⟩) (includeChild 80 n03519 (includeChild 96 n03521 (noneLeft _))) (by decide +kernel)
theorem n03522 : Solved ⟨8,0x5030282118110907,3,0x1000000000000000000000000⟩ :=
  smaller 0x75643120 0x6534210 7 (by decide +kernel)
theorem n03523 : Solved ⟨8,0x6030282118110907,3,0x0⟩ :=
  smaller 0x76325410 0x6453210 7 (by decide +kernel)
theorem n03507 : Solved ⟨7,0x30282118110907,4,0x1000101160000000000000000⟩ :=
  fork (s:=⟨7,0x30282118110907,4,0x1000101160000000000000000⟩) (includeChild 65 n03508 (includeChild 66 n03509 (includeChild 68 n03517 (includeChild 72 n03518 (includeChild 80 n03522 (includeChild 96 n03523 (noneLeft _))))))) (by decide +kernel)
theorem n03524 : Solved ⟨7,0x41282118110907,4,0x1000101140000000000000000⟩ :=
  overfull 0 (by decide +kernel)
theorem n03526 : Solved ⟨8,0x4442282118110907,3,0x1000101000000000000000000⟩ :=
  smaller 0x54321760 0x5436201 2 (by decide +kernel)
theorem n03529 : Solved ⟨10,0x60504842282118110907,1,0x0⟩ :=
  fork (s:=⟨10,0x60504842282118110907,1,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n03528 : Solved ⟨9,0x504842282118110907,2,0x1000000000000000000000000⟩ :=
  fork (s:=⟨9,0x504842282118110907,2,0x1000000000000000000000000⟩) (includeChild 96 n03529 (noneLeft _)) (by decide +kernel)
theorem n03530 : Solved ⟨9,0x604842282118110907,2,0x0⟩ :=
  smaller 0x876325410 0x6453210 8 (by decide +kernel)
theorem n03527 : Solved ⟨8,0x4842282118110907,3,0x1000100000000000000000000⟩ :=
  fork (s:=⟨8,0x4842282118110907,3,0x1000100000000000000000000⟩) (includeChild 80 n03528 (includeChild 96 n03530 (noneLeft _))) (by decide +kernel)
theorem n03532 : Solved ⟨9,0x605042282118110907,2,0x0⟩ :=
  fork (s:=⟨9,0x605042282118110907,2,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n03531 : Solved ⟨8,0x5042282118110907,3,0x1000000000000000000000000⟩ :=
  fork (s:=⟨8,0x5042282118110907,3,0x1000000000000000000000000⟩) (includeChild 96 n03532 (noneLeft _)) (by decide +kernel)
theorem n03533 : Solved ⟨8,0x6042282118110907,3,0x0⟩ :=
  smaller 0x76325410 0x6453210 7 (by decide +kernel)
theorem n03525 : Solved ⟨7,0x42282118110907,4,0x1000101100000000000000000⟩ :=
  fork (s:=⟨7,0x42282118110907,4,0x1000101100000000000000000⟩) (includeChild 68 n03526 (includeChild 72 n03527 (includeChild 80 n03531 (includeChild 96 n03533 (noneLeft _))))) (by decide +kernel)
theorem n03534 : Solved ⟨7,0x44282118110907,4,0x1000101000000000000000000⟩ :=
  smaller 0x6543210 0x6543120 6 (by decide +kernel)
theorem n03537 : Solved ⟨9,0x605048282118110907,2,0x0⟩ :=
  fork (s:=⟨9,0x605048282118110907,2,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n03536 : Solved ⟨8,0x5048282118110907,3,0x1000000000000000000000000⟩ :=
  fork (s:=⟨8,0x5048282118110907,3,0x1000000000000000000000000⟩) (includeChild 96 n03537 (noneLeft _)) (by decide +kernel)
theorem n03538 : Solved ⟨8,0x6048282118110907,3,0x0⟩ :=
  smaller 0x76325410 0x6453210 7 (by decide +kernel)
theorem n03535 : Solved ⟨7,0x48282118110907,4,0x1000100000000000000000000⟩ :=
  fork (s:=⟨7,0x48282118110907,4,0x1000100000000000000000000⟩) (includeChild 80 n03536 (includeChild 96 n03538 (noneLeft _))) (by decide +kernel)
theorem n03540 : Solved ⟨8,0x6050282118110907,3,0x0⟩ :=
  fork (s:=⟨8,0x6050282118110907,3,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n03539 : Solved ⟨7,0x50282118110907,4,0x1000000000000000000000000⟩ :=
  fork (s:=⟨7,0x50282118110907,4,0x1000000000000000000000000⟩) (includeChild 96 n03540 (noneLeft _)) (by decide +kernel)
theorem n03541 : Solved ⟨7,0x60282118110907,4,0x0⟩ :=
  smaller 0x6325410 0x6453210 6 (by decide +kernel)
theorem n03506 : Solved ⟨6,0x282118110907,5,0x1000101160001000000000000⟩ :=
  fork (s:=⟨6,0x282118110907,5,0x1000101160001000000000000⟩) (includeChild 48 n03507 (includeChild 65 n03524 (includeChild 66 n03525 (includeChild 68 n03534 (includeChild 72 n03535 (includeChild 80 n03539 (includeChild 96 n03541 (noneLeft _)))))))) (by decide +kernel)
theorem n03542 : Solved ⟨6,0x302118110907,5,0x1000101160000000000000000⟩ :=
  smaller 0x543120 0x6534210 5 (by decide +kernel)
theorem n03543 : Solved ⟨6,0x412118110907,5,0x1000101140000000000000000⟩ :=
  overfull 0 (by decide +kernel)
theorem n03545 : Solved ⟨7,0x44422118110907,4,0x1000101000000000000000000⟩ :=
  smaller 0x4321650 0x5436201 2 (by decide +kernel)
theorem n03548 : Solved ⟨9,0x605048422118110907,2,0x0⟩ :=
  fork (s:=⟨9,0x605048422118110907,2,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n03547 : Solved ⟨8,0x5048422118110907,3,0x1000000000000000000000000⟩ :=
  fork (s:=⟨8,0x5048422118110907,3,0x1000000000000000000000000⟩) (includeChild 96 n03548 (noneLeft _)) (by decide +kernel)
theorem n03549 : Solved ⟨8,0x6048422118110907,3,0x0⟩ :=
  fork (s:=⟨8,0x6048422118110907,3,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n03546 : Solved ⟨7,0x48422118110907,4,0x1000100000000000000000000⟩ :=
  fork (s:=⟨7,0x48422118110907,4,0x1000100000000000000000000⟩) (includeChild 80 n03547 (includeChild 96 n03549 (noneLeft _))) (by decide +kernel)
theorem n03550 : Solved ⟨7,0x50422118110907,4,0x1000000000000000000000000⟩ :=
  smaller 0x6543120 0x6534210 6 (by decide +kernel)
theorem n03551 : Solved ⟨7,0x60422118110907,4,0x0⟩ :=
  fork (s:=⟨7,0x60422118110907,4,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n03544 : Solved ⟨6,0x422118110907,5,0x1000101100000000000000000⟩ :=
  fork (s:=⟨6,0x422118110907,5,0x1000101100000000000000000⟩) (includeChild 68 n03545 (includeChild 72 n03546 (includeChild 80 n03550 (includeChild 96 n03551 (noneLeft _))))) (by decide +kernel)
theorem n03552 : Solved ⟨6,0x442118110907,5,0x1000101000000000000000000⟩ :=
  smaller 0x543210 0x6543120 5 (by decide +kernel)
theorem n03555 : Solved ⟨8,0x6050482118110907,3,0x0⟩ :=
  fork (s:=⟨8,0x6050482118110907,3,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n03554 : Solved ⟨7,0x50482118110907,4,0x1000000000000000000000000⟩ :=
  fork (s:=⟨7,0x50482118110907,4,0x1000000000000000000000000⟩) (includeChild 96 n03555 (noneLeft _)) (by decide +kernel)
theorem n03556 : Solved ⟨7,0x60482118110907,4,0x0⟩ :=
  fork (s:=⟨7,0x60482118110907,4,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n03553 : Solved ⟨6,0x482118110907,5,0x1000100000000000000000000⟩ :=
  fork (s:=⟨6,0x482118110907,5,0x1000100000000000000000000⟩) (includeChild 80 n03554 (includeChild 96 n03556 (noneLeft _))) (by decide +kernel)
theorem n03557 : Solved ⟨6,0x502118110907,5,0x1000000000000000000000000⟩ :=
  smaller 0x543120 0x6534210 5 (by decide +kernel)
theorem n03558 : Solved ⟨6,0x602118110907,5,0x0⟩ :=
  fork (s:=⟨6,0x602118110907,5,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n03503 : Solved ⟨5,0x2118110907,6,0x1000101160001011400000000⟩ :=
  fork (s:=⟨5,0x2118110907,6,0x1000101160001011400000000⟩) (includeChild 34 n03504 (includeChild 36 n03505 (includeChild 40 n03506 (includeChild 48 n03542 (includeChild 65 n03543 (includeChild 66 n03544 (includeChild 68 n03552 (includeChild 72 n03553 (includeChild 80 n03557 (includeChild 96 n03558 (noneLeft _))))))))))) (by decide +kernel)
theorem n03560 : Solved ⟨6,0x242218110907,5,0x1000101160001010000000000⟩ :=
  smaller 0x321540 0x6435201 2 (by decide +kernel)
theorem n03563 : Solved ⟨8,0x4130282218110907,3,0x1000101140000000000000000⟩ :=
  smaller 0x65473210 0x5643210 4 (by decide +kernel)
theorem n03565 : Solved ⟨9,0x444230282218110907,2,0x1000101000000000000000000⟩ :=
  smaller 0x654873210 0x5643210 5 (by decide +kernel)
theorem n03568 : Solved ⟨11,0x6050484230282218110907,0,0x0⟩ :=
  identify 1122 0xfedcb471235869a0 0x2103456 (by decide +kernel)
theorem n03567 : Solved ⟨10,0x50484230282218110907,1,0x1000000000000000000000000⟩ :=
  fork (s:=⟨10,0x50484230282218110907,1,0x1000000000000000000000000⟩) (includeChild 96 n03568 (noneLeft _)) (by decide +kernel)
theorem n03569 : Solved ⟨10,0x60484230282218110907,1,0x0⟩ :=
  fork (s:=⟨10,0x60484230282218110907,1,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n03566 : Solved ⟨9,0x484230282218110907,2,0x1000100000000000000000000⟩ :=
  fork (s:=⟨9,0x484230282218110907,2,0x1000100000000000000000000⟩) (includeChild 80 n03567 (includeChild 96 n03569 (noneLeft _))) (by decide +kernel)
theorem n03570 : Solved ⟨9,0x504230282218110907,2,0x1000000000000000000000000⟩ :=
  smaller 0x875643120 0x6534210 8 (by decide +kernel)
theorem n03571 : Solved ⟨9,0x604230282218110907,2,0x0⟩ :=
  fork (s:=⟨9,0x604230282218110907,2,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n03564 : Solved ⟨8,0x4230282218110907,3,0x1000101100000000000000000⟩ :=
  fork (s:=⟨8,0x4230282218110907,3,0x1000101100000000000000000⟩) (includeChild 68 n03565 (includeChild 72 n03566 (includeChild 80 n03570 (includeChild 96 n03571 (noneLeft _))))) (by decide +kernel)
theorem n03575 : Solved ⟨11,0x6050484430282218110907,0,0x0⟩ :=
  identify 1123 0xfedcb741235869a0 0x2103456 (by decide +kernel)
theorem n03574 : Solved ⟨10,0x50484430282218110907,1,0x1000000000000000000000000⟩ :=
  fork (s:=⟨10,0x50484430282218110907,1,0x1000000000000000000000000⟩) (includeChild 96 n03575 (noneLeft _)) (by decide +kernel)
theorem n03576 : Solved ⟨10,0x60484430282218110907,1,0x0⟩ :=
  fork (s:=⟨10,0x60484430282218110907,1,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n03573 : Solved ⟨9,0x484430282218110907,2,0x1000100000000000000000000⟩ :=
  fork (s:=⟨9,0x484430282218110907,2,0x1000100000000000000000000⟩) (includeChild 80 n03574 (includeChild 96 n03576 (noneLeft _))) (by decide +kernel)
theorem n03577 : Solved ⟨9,0x504430282218110907,2,0x1000000000000000000000000⟩ :=
  smaller 0x875643120 0x6534210 8 (by decide +kernel)
theorem n03578 : Solved ⟨9,0x604430282218110907,2,0x0⟩ :=
  fork (s:=⟨9,0x604430282218110907,2,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n03572 : Solved ⟨8,0x4430282218110907,3,0x1000101000000000000000000⟩ :=
  fork (s:=⟨8,0x4430282218110907,3,0x1000101000000000000000000⟩) (includeChild 72 n03573 (includeChild 80 n03577 (includeChild 96 n03578 (noneLeft _)))) (by decide +kernel)
theorem n03581 : Solved ⟨10,0x60504830282218110907,1,0x0⟩ :=
  fork (s:=⟨10,0x60504830282218110907,1,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n03580 : Solved ⟨9,0x504830282218110907,2,0x1000000000000000000000000⟩ :=
  fork (s:=⟨9,0x504830282218110907,2,0x1000000000000000000000000⟩) (includeChild 96 n03581 (noneLeft _)) (by decide +kernel)
theorem n03582 : Solved ⟨9,0x604830282218110907,2,0x0⟩ :=
  fork (s:=⟨9,0x604830282218110907,2,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n03579 : Solved ⟨8,0x4830282218110907,3,0x1000100000000000000000000⟩ :=
  fork (s:=⟨8,0x4830282218110907,3,0x1000100000000000000000000⟩) (includeChild 80 n03580 (includeChild 96 n03582 (noneLeft _))) (by decide +kernel)
theorem n03583 : Solved ⟨8,0x5030282218110907,3,0x1000000000000000000000000⟩ :=
  smaller 0x75643120 0x6534210 7 (by decide +kernel)
theorem n03584 : Solved ⟨8,0x6030282218110907,3,0x0⟩ :=
  fork (s:=⟨8,0x6030282218110907,3,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n03562 : Solved ⟨7,0x30282218110907,4,0x1000101160000000000000000⟩ :=
  fork (s:=⟨7,0x30282218110907,4,0x1000101160000000000000000⟩) (includeChild 65 n03563 (includeChild 66 n03564 (includeChild 68 n03572 (includeChild 72 n03579 (includeChild 80 n03583 (includeChild 96 n03584 (noneLeft _))))))) (by decide +kernel)
theorem n03585 : Solved ⟨7,0x41282218110907,4,0x1000101140000000000000000⟩ :=
  smaller 0x5463210 0x5643210 4 (by decide +kernel)
theorem n03587 : Solved ⟨8,0x4442282218110907,3,0x1000101000000000000000000⟩ :=
  smaller 0x54763210 0x5643210 5 (by decide +kernel)
theorem n03589 : Solved ⟨9,0x504842282218110907,2,0x1000000000000000000000000⟩ :=
  smaller 0x548763210 0x5643210 6 (by decide +kernel)
theorem n03590 : Solved ⟨9,0x604842282218110907,2,0x0⟩ :=
  smaller 0x327518640 0x4365201 6 (by decide +kernel)
theorem n03588 : Solved ⟨8,0x4842282218110907,3,0x1000100000000000000000000⟩ :=
  fork (s:=⟨8,0x4842282218110907,3,0x1000100000000000000000000⟩) (includeChild 80 n03589 (includeChild 96 n03590 (noneLeft _))) (by decide +kernel)
theorem n03592 : Solved ⟨9,0x605042282218110907,2,0x0⟩ :=
  fork (s:=⟨9,0x605042282218110907,2,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n03591 : Solved ⟨8,0x5042282218110907,3,0x1000000000000000000000000⟩ :=
  fork (s:=⟨8,0x5042282218110907,3,0x1000000000000000000000000⟩) (includeChild 96 n03592 (noneLeft _)) (by decide +kernel)
theorem n03593 : Solved ⟨8,0x6042282218110907,3,0x0⟩ :=
  fork (s:=⟨8,0x6042282218110907,3,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n03586 : Solved ⟨7,0x42282218110907,4,0x1000101100000000000000000⟩ :=
  fork (s:=⟨7,0x42282218110907,4,0x1000101100000000000000000⟩) (includeChild 68 n03587 (includeChild 72 n03588 (includeChild 80 n03591 (includeChild 96 n03593 (noneLeft _))))) (by decide +kernel)
theorem n03596 : Solved ⟨9,0x504844282218110907,2,0x1000000000000000000000000⟩ :=
  smaller 0x548763210 0x5643120 6 (by decide +kernel)
theorem n03597 : Solved ⟨9,0x604844282218110907,2,0x0⟩ :=
  fork (s:=⟨9,0x604844282218110907,2,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n03595 : Solved ⟨8,0x4844282218110907,3,0x1000100000000000000000000⟩ :=
  fork (s:=⟨8,0x4844282218110907,3,0x1000100000000000000000000⟩) (includeChild 80 n03596 (includeChild 96 n03597 (noneLeft _))) (by decide +kernel)
theorem n03599 : Solved ⟨9,0x605044282218110907,2,0x0⟩ :=
  fork (s:=⟨9,0x605044282218110907,2,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n03598 : Solved ⟨8,0x5044282218110907,3,0x1000000000000000000000000⟩ :=
  fork (s:=⟨8,0x5044282218110907,3,0x1000000000000000000000000⟩) (includeChild 96 n03599 (noneLeft _)) (by decide +kernel)
theorem n03600 : Solved ⟨8,0x6044282218110907,3,0x0⟩ :=
  fork (s:=⟨8,0x6044282218110907,3,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n03594 : Solved ⟨7,0x44282218110907,4,0x1000101000000000000000000⟩ :=
  fork (s:=⟨7,0x44282218110907,4,0x1000101000000000000000000⟩) (includeChild 72 n03595 (includeChild 80 n03598 (includeChild 96 n03600 (noneLeft _)))) (by decide +kernel)
theorem n03603 : Solved ⟨9,0x605048282218110907,2,0x0⟩ :=
  fork (s:=⟨9,0x605048282218110907,2,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n03602 : Solved ⟨8,0x5048282218110907,3,0x1000000000000000000000000⟩ :=
  fork (s:=⟨8,0x5048282218110907,3,0x1000000000000000000000000⟩) (includeChild 96 n03603 (noneLeft _)) (by decide +kernel)
theorem n03604 : Solved ⟨8,0x6048282218110907,3,0x0⟩ :=
  fork (s:=⟨8,0x6048282218110907,3,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n03601 : Solved ⟨7,0x48282218110907,4,0x1000100000000000000000000⟩ :=
  fork (s:=⟨7,0x48282218110907,4,0x1000100000000000000000000⟩) (includeChild 80 n03602 (includeChild 96 n03604 (noneLeft _))) (by decide +kernel)
theorem n03606 : Solved ⟨8,0x6050282218110907,3,0x0⟩ :=
  fork (s:=⟨8,0x6050282218110907,3,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n03605 : Solved ⟨7,0x50282218110907,4,0x1000000000000000000000000⟩ :=
  fork (s:=⟨7,0x50282218110907,4,0x1000000000000000000000000⟩) (includeChild 96 n03606 (noneLeft _)) (by decide +kernel)
theorem n03607 : Solved ⟨7,0x60282218110907,4,0x0⟩ :=
  fork (s:=⟨7,0x60282218110907,4,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n03561 : Solved ⟨6,0x282218110907,5,0x1000101160001000000000000⟩ :=
  fork (s:=⟨6,0x282218110907,5,0x1000101160001000000000000⟩) (includeChild 48 n03562 (includeChild 65 n03585 (includeChild 66 n03586 (includeChild 68 n03594 (includeChild 72 n03601 (includeChild 80 n03605 (includeChild 96 n03607 (noneLeft _)))))))) (by decide +kernel)
theorem n03608 : Solved ⟨6,0x302218110907,5,0x1000101160000000000000000⟩ :=
  smaller 0x543120 0x6534210 5 (by decide +kernel)
theorem n03609 : Solved ⟨6,0x412218110907,5,0x1000101140000000000000000⟩ :=
  smaller 0x453210 0x5643210 4 (by decide +kernel)
theorem n03611 : Solved ⟨7,0x44422218110907,4,0x1000101000000000000000000⟩ :=
  smaller 0x4653210 0x5643210 5 (by decide +kernel)
theorem n03612 : Solved ⟨7,0x48422218110907,4,0x1000100000000000000000000⟩ :=
  smaller 0x4653210 0x5643210 5 (by decide +kernel)
theorem n03613 : Solved ⟨7,0x50422218110907,4,0x1000000000000000000000000⟩ :=
  smaller 0x4653210 0x5643210 5 (by decide +kernel)
theorem n03614 : Solved ⟨7,0x60422218110907,4,0x0⟩ :=
  fork (s:=⟨7,0x60422218110907,4,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n03610 : Solved ⟨6,0x422218110907,5,0x1000101100000000000000000⟩ :=
  fork (s:=⟨6,0x422218110907,5,0x1000101100000000000000000⟩) (includeChild 68 n03611 (includeChild 72 n03612 (includeChild 80 n03613 (includeChild 96 n03614 (noneLeft _))))) (by decide +kernel)
theorem n03616 : Solved ⟨7,0x48442218110907,4,0x1000100000000000000000000⟩ :=
  smaller 0x4653210 0x5643120 5 (by decide +kernel)
theorem n03617 : Solved ⟨7,0x50442218110907,4,0x1000000000000000000000000⟩ :=
  smaller 0x6543120 0x6534210 6 (by decide +kernel)
theorem n03618 : Solved ⟨7,0x60442218110907,4,0x0⟩ :=
  fork (s:=⟨7,0x60442218110907,4,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n03615 : Solved ⟨6,0x442218110907,5,0x1000101000000000000000000⟩ :=
  fork (s:=⟨6,0x442218110907,5,0x1000101000000000000000000⟩) (includeChild 72 n03616 (includeChild 80 n03617 (includeChild 96 n03618 (noneLeft _)))) (by decide +kernel)
theorem n03621 : Solved ⟨8,0x6050482218110907,3,0x0⟩ :=
  fork (s:=⟨8,0x6050482218110907,3,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n03620 : Solved ⟨7,0x50482218110907,4,0x1000000000000000000000000⟩ :=
  fork (s:=⟨7,0x50482218110907,4,0x1000000000000000000000000⟩) (includeChild 96 n03621 (noneLeft _)) (by decide +kernel)
theorem n03622 : Solved ⟨7,0x60482218110907,4,0x0⟩ :=
  fork (s:=⟨7,0x60482218110907,4,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n03619 : Solved ⟨6,0x482218110907,5,0x1000100000000000000000000⟩ :=
  fork (s:=⟨6,0x482218110907,5,0x1000100000000000000000000⟩) (includeChild 80 n03620 (includeChild 96 n03622 (noneLeft _))) (by decide +kernel)
theorem n03623 : Solved ⟨6,0x502218110907,5,0x1000000000000000000000000⟩ :=
  smaller 0x543120 0x6534210 5 (by decide +kernel)
theorem n03624 : Solved ⟨6,0x602218110907,5,0x0⟩ :=
  fork (s:=⟨6,0x602218110907,5,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n03559 : Solved ⟨5,0x2218110907,6,0x1000101160001011000000000⟩ :=
  fork (s:=⟨5,0x2218110907,6,0x1000101160001011000000000⟩) (includeChild 36 n03560 (includeChild 40 n03561 (includeChild 48 n03608 (includeChild 65 n03609 (includeChild 66 n03610 (includeChild 68 n03615 (includeChild 72 n03619 (includeChild 80 n03623 (includeChild 96 n03624 (noneLeft _)))))))))) (by decide +kernel)
theorem n03625 : Solved ⟨5,0x2418110907,6,0x1000101160001010000000000⟩ :=
  smaller 0x43210 0x6543120 4 (by decide +kernel)
theorem n03628 : Solved ⟨7,0x41302818110907,4,0x1000101140000000000000000⟩ :=
  smaller 0x5463210 0x5643210 4 (by decide +kernel)
theorem n03629 : Solved ⟨7,0x42302818110907,4,0x1000101100000000000000000⟩ :=
  smaller 0x5463210 0x5643210 4 (by decide +kernel)
theorem n03630 : Solved ⟨7,0x44302818110907,4,0x1000101000000000000000000⟩ :=
  smaller 0x5463210 0x5643210 4 (by decide +kernel)
theorem n03633 : Solved ⟨9,0x605048302818110907,2,0x0⟩ :=
  fork (s:=⟨9,0x605048302818110907,2,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n03632 : Solved ⟨8,0x5048302818110907,3,0x1000000000000000000000000⟩ :=
  fork (s:=⟨8,0x5048302818110907,3,0x1000000000000000000000000⟩) (includeChild 96 n03633 (noneLeft _)) (by decide +kernel)
theorem n03634 : Solved ⟨8,0x6048302818110907,3,0x0⟩ :=
  fork (s:=⟨8,0x6048302818110907,3,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n03631 : Solved ⟨7,0x48302818110907,4,0x1000100000000000000000000⟩ :=
  fork (s:=⟨7,0x48302818110907,4,0x1000100000000000000000000⟩) (includeChild 80 n03632 (includeChild 96 n03634 (noneLeft _))) (by decide +kernel)
theorem n03635 : Solved ⟨7,0x50302818110907,4,0x1000000000000000000000000⟩ :=
  smaller 0x6453120 0x6534210 6 (by decide +kernel)
theorem n03636 : Solved ⟨7,0x60302818110907,4,0x0⟩ :=
  fork (s:=⟨7,0x60302818110907,4,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n03627 : Solved ⟨6,0x302818110907,5,0x1000101160000000000000000⟩ :=
  fork (s:=⟨6,0x302818110907,5,0x1000101160000000000000000⟩) (includeChild 65 n03628 (includeChild 66 n03629 (includeChild 68 n03630 (includeChild 72 n03631 (includeChild 80 n03635 (includeChild 96 n03636 (noneLeft _))))))) (by decide +kernel)
theorem n03637 : Solved ⟨6,0x412818110907,5,0x1000101140000000000000000⟩ :=
  smaller 0x453210 0x5643210 4 (by decide +kernel)
theorem n03638 : Solved ⟨6,0x422818110907,5,0x1000101100000000000000000⟩ :=
  smaller 0x453210 0x5643210 4 (by decide +kernel)
theorem n03639 : Solved ⟨6,0x442818110907,5,0x1000101000000000000000000⟩ :=
  smaller 0x453210 0x5643210 4 (by decide +kernel)
theorem n03641 : Solved ⟨7,0x50482818110907,4,0x1000000000000000000000000⟩ :=
  smaller 0x4653210 0x5643210 5 (by decide +kernel)
theorem n03642 : Solved ⟨7,0x60482818110907,4,0x0⟩ :=
  fork (s:=⟨7,0x60482818110907,4,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n03640 : Solved ⟨6,0x482818110907,5,0x1000100000000000000000000⟩ :=
  fork (s:=⟨6,0x482818110907,5,0x1000100000000000000000000⟩) (includeChild 80 n03641 (includeChild 96 n03642 (noneLeft _))) (by decide +kernel)
theorem n03644 : Solved ⟨7,0x60502818110907,4,0x0⟩ :=
  fork (s:=⟨7,0x60502818110907,4,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n03643 : Solved ⟨6,0x502818110907,5,0x1000000000000000000000000⟩ :=
  fork (s:=⟨6,0x502818110907,5,0x1000000000000000000000000⟩) (includeChild 96 n03644 (noneLeft _)) (by decide +kernel)
theorem n03645 : Solved ⟨6,0x602818110907,5,0x0⟩ :=
  fork (s:=⟨6,0x602818110907,5,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n03626 : Solved ⟨5,0x2818110907,6,0x1000101160001000000000000⟩ :=
  fork (s:=⟨5,0x2818110907,6,0x1000101160001000000000000⟩) (includeChild 48 n03627 (includeChild 65 n03637 (includeChild 66 n03638 (includeChild 68 n03639 (includeChild 72 n03640 (includeChild 80 n03643 (includeChild 96 n03645 (noneLeft _)))))))) (by decide +kernel)
theorem n03646 : Solved ⟨5,0x3018110907,6,0x1000101160000000000000000⟩ :=
  smaller 0x43120 0x6534210 4 (by decide +kernel)
theorem n03647 : Solved ⟨5,0x4118110907,6,0x1000101140000000000000000⟩ :=
  smaller 0x43210 0x5643210 4 (by decide +kernel)
theorem n03648 : Solved ⟨5,0x4218110907,6,0x1000101100000000000000000⟩ :=
  smaller 0x43210 0x5643210 4 (by decide +kernel)
theorem n03649 : Solved ⟨5,0x4418110907,6,0x1000101000000000000000000⟩ :=
  smaller 0x43210 0x5643210 4 (by decide +kernel)
theorem n03650 : Solved ⟨5,0x4818110907,6,0x1000100000000000000000000⟩ :=
  smaller 0x43210 0x5643210 4 (by decide +kernel)
theorem n03651 : Solved ⟨5,0x5018110907,6,0x1000000000000000000000000⟩ :=
  smaller 0x43210 0x5643210 4 (by decide +kernel)
theorem n03652 : Solved ⟨5,0x6018110907,6,0x0⟩ :=
  fork (s:=⟨5,0x6018110907,6,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n03502 : Solved ⟨4,0x18110907,7,0x1000101160001011600000000⟩ :=
  fork (s:=⟨4,0x18110907,7,0x1000101160001011600000000⟩) (includeChild 33 n03503 (includeChild 34 n03559 (includeChild 36 n03625 (includeChild 40 n03626 (includeChild 48 n03646 (includeChild 65 n03647 (includeChild 66 n03648 (includeChild 68 n03649 (includeChild 72 n03650 (includeChild 80 n03651 (includeChild 96 n03652 (noneLeft _)))))))))))) (by decide +kernel)
theorem n03654 : Solved ⟨5,0x2221110907,6,0x1000101160001011000000000⟩ :=
  smaller 0x24310 0x6453210 3 (by decide +kernel)
theorem n03655 : Solved ⟨5,0x2421110907,6,0x1000101160001010000000000⟩ :=
  smaller 0x24310 0x6453210 3 (by decide +kernel)
theorem n03656 : Solved ⟨5,0x2821110907,6,0x1000101160001000000000000⟩ :=
  smaller 0x24310 0x6453210 3 (by decide +kernel)
theorem n03657 : Solved ⟨5,0x3021110907,6,0x1000101160000000000000000⟩ :=
  smaller 0x43120 0x6534210 4 (by decide +kernel)
theorem n03658 : Solved ⟨5,0x4121110907,6,0x1000101140000000000000000⟩ :=
  overfull 0 (by decide +kernel)
theorem n03660 : Solved ⟨6,0x444221110907,5,0x1000101000000000000000000⟩ :=
  smaller 0x321540 0x5436201 2 (by decide +kernel)
theorem n03663 : Solved ⟨8,0x6050484221110907,3,0x0⟩ :=
  fork (s:=⟨8,0x6050484221110907,3,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n03662 : Solved ⟨7,0x50484221110907,4,0x1000000000000000000000000⟩ :=
  fork (s:=⟨7,0x50484221110907,4,0x1000000000000000000000000⟩) (includeChild 96 n03663 (noneLeft _)) (by decide +kernel)
theorem n03664 : Solved ⟨7,0x60484221110907,4,0x0⟩ :=
  smaller 0x6542310 0x6453210 6 (by decide +kernel)
theorem n03661 : Solved ⟨6,0x484221110907,5,0x1000100000000000000000000⟩ :=
  fork (s:=⟨6,0x484221110907,5,0x1000100000000000000000000⟩) (includeChild 80 n03662 (includeChild 96 n03664 (noneLeft _))) (by decide +kernel)
theorem n03665 : Solved ⟨6,0x504221110907,5,0x1000000000000000000000000⟩ :=
  smaller 0x543120 0x6534210 5 (by decide +kernel)
theorem n03666 : Solved ⟨6,0x604221110907,5,0x0⟩ :=
  smaller 0x542310 0x6453210 5 (by decide +kernel)
theorem n03659 : Solved ⟨5,0x4221110907,6,0x1000101100000000000000000⟩ :=
  fork (s:=⟨5,0x4221110907,6,0x1000101100000000000000000⟩) (includeChild 68 n03660 (includeChild 72 n03661 (includeChild 80 n03665 (includeChild 96 n03666 (noneLeft _))))) (by decide +kernel)
theorem n03667 : Solved ⟨5,0x4421110907,6,0x1000101000000000000000000⟩ :=
  smaller 0x43210 0x6543120 4 (by decide +kernel)
theorem n03670 : Solved ⟨7,0x60504821110907,4,0x0⟩ :=
  fork (s:=⟨7,0x60504821110907,4,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n03669 : Solved ⟨6,0x504821110907,5,0x1000000000000000000000000⟩ :=
  fork (s:=⟨6,0x504821110907,5,0x1000000000000000000000000⟩) (includeChild 96 n03670 (noneLeft _)) (by decide +kernel)
theorem n03671 : Solved ⟨6,0x604821110907,5,0x0⟩ :=
  smaller 0x542310 0x6453210 5 (by decide +kernel)
theorem n03668 : Solved ⟨5,0x4821110907,6,0x1000100000000000000000000⟩ :=
  fork (s:=⟨5,0x4821110907,6,0x1000100000000000000000000⟩) (includeChild 80 n03669 (includeChild 96 n03671 (noneLeft _))) (by decide +kernel)
theorem n03672 : Solved ⟨5,0x5021110907,6,0x1000000000000000000000000⟩ :=
  smaller 0x43120 0x6534210 4 (by decide +kernel)
theorem n03673 : Solved ⟨5,0x6021110907,6,0x0⟩ :=
  smaller 0x42310 0x6453210 4 (by decide +kernel)
theorem n03653 : Solved ⟨4,0x21110907,7,0x1000101160001011400000000⟩ :=
  fork (s:=⟨4,0x21110907,7,0x1000101160001011400000000⟩) (includeChild 34 n03654 (includeChild 36 n03655 (includeChild 40 n03656 (includeChild 48 n03657 (includeChild 65 n03658 (includeChild 66 n03659 (includeChild 68 n03667 (includeChild 72 n03668 (includeChild 80 n03672 (includeChild 96 n03673 (noneLeft _))))))))))) (by decide +kernel)
theorem n03675 : Solved ⟨5,0x2422110907,6,0x1000101160001010000000000⟩ :=
  smaller 0x21430 0x6435201 2 (by decide +kernel)
theorem n03678 : Solved ⟨7,0x41302822110907,4,0x1000101140000000000000000⟩ :=
  smaller 0x5436210 0x5643210 3 (by decide +kernel)
theorem n03680 : Solved ⟨8,0x4442302822110907,3,0x1000101000000000000000000⟩ :=
  smaller 0x54376210 0x5643210 4 (by decide +kernel)
theorem n03683 : Solved ⟨10,0x60504842302822110907,1,0x0⟩ :=
  smaller 0x8527419630 0x4365201 3 (by decide +kernel)
theorem n03682 : Solved ⟨9,0x504842302822110907,2,0x1000000000000000000000000⟩ :=
  fork (s:=⟨9,0x504842302822110907,2,0x1000000000000000000000000⟩) (includeChild 96 n03683 (noneLeft _)) (by decide +kernel)
theorem n03684 : Solved ⟨9,0x604842302822110907,2,0x0⟩ :=
  smaller 0x527418630 0x4365201 3 (by decide +kernel)
theorem n03681 : Solved ⟨8,0x4842302822110907,3,0x1000100000000000000000000⟩ :=
  fork (s:=⟨8,0x4842302822110907,3,0x1000100000000000000000000⟩) (includeChild 80 n03682 (includeChild 96 n03684 (noneLeft _))) (by decide +kernel)
theorem n03685 : Solved ⟨8,0x5042302822110907,3,0x1000000000000000000000000⟩ :=
  smaller 0x76453120 0x6534210 7 (by decide +kernel)
theorem n03686 : Solved ⟨8,0x6042302822110907,3,0x0⟩ :=
  smaller 0x52417630 0x4365201 3 (by decide +kernel)
theorem n03679 : Solved ⟨7,0x42302822110907,4,0x1000101100000000000000000⟩ :=
  fork (s:=⟨7,0x42302822110907,4,0x1000101100000000000000000⟩) (includeChild 68 n03680 (includeChild 72 n03681 (includeChild 80 n03685 (includeChild 96 n03686 (noneLeft _))))) (by decide +kernel)
theorem n03690 : Solved ⟨10,0x60504844302822110907,1,0x0⟩ :=
  fork (s:=⟨10,0x60504844302822110907,1,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n03689 : Solved ⟨9,0x504844302822110907,2,0x1000000000000000000000000⟩ :=
  fork (s:=⟨9,0x504844302822110907,2,0x1000000000000000000000000⟩) (includeChild 96 n03690 (noneLeft _)) (by decide +kernel)
theorem n03691 : Solved ⟨9,0x604844302822110907,2,0x0⟩ :=
  fork (s:=⟨9,0x604844302822110907,2,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n03688 : Solved ⟨8,0x4844302822110907,3,0x1000100000000000000000000⟩ :=
  fork (s:=⟨8,0x4844302822110907,3,0x1000100000000000000000000⟩) (includeChild 80 n03689 (includeChild 96 n03691 (noneLeft _))) (by decide +kernel)
theorem n03692 : Solved ⟨8,0x5044302822110907,3,0x1000000000000000000000000⟩ :=
  smaller 0x76453120 0x6534210 7 (by decide +kernel)
theorem n03693 : Solved ⟨8,0x6044302822110907,3,0x0⟩ :=
  fork (s:=⟨8,0x6044302822110907,3,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n03687 : Solved ⟨7,0x44302822110907,4,0x1000101000000000000000000⟩ :=
  fork (s:=⟨7,0x44302822110907,4,0x1000101000000000000000000⟩) (includeChild 72 n03688 (includeChild 80 n03692 (includeChild 96 n03693 (noneLeft _)))) (by decide +kernel)
theorem n03696 : Solved ⟨9,0x605048302822110907,2,0x0⟩ :=
  fork (s:=⟨9,0x605048302822110907,2,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n03695 : Solved ⟨8,0x5048302822110907,3,0x1000000000000000000000000⟩ :=
  fork (s:=⟨8,0x5048302822110907,3,0x1000000000000000000000000⟩) (includeChild 96 n03696 (noneLeft _)) (by decide +kernel)
theorem n03697 : Solved ⟨8,0x6048302822110907,3,0x0⟩ :=
  fork (s:=⟨8,0x6048302822110907,3,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n03694 : Solved ⟨7,0x48302822110907,4,0x1000100000000000000000000⟩ :=
  fork (s:=⟨7,0x48302822110907,4,0x1000100000000000000000000⟩) (includeChild 80 n03695 (includeChild 96 n03697 (noneLeft _))) (by decide +kernel)
theorem n03698 : Solved ⟨7,0x50302822110907,4,0x1000000000000000000000000⟩ :=
  smaller 0x6453120 0x6534210 6 (by decide +kernel)
theorem n03699 : Solved ⟨7,0x60302822110907,4,0x0⟩ :=
  fork (s:=⟨7,0x60302822110907,4,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n03677 : Solved ⟨6,0x302822110907,5,0x1000101160000000000000000⟩ :=
  fork (s:=⟨6,0x302822110907,5,0x1000101160000000000000000⟩) (includeChild 65 n03678 (includeChild 66 n03679 (includeChild 68 n03687 (includeChild 72 n03694 (includeChild 80 n03698 (includeChild 96 n03699 (noneLeft _))))))) (by decide +kernel)
theorem n03700 : Solved ⟨6,0x412822110907,5,0x1000101140000000000000000⟩ :=
  smaller 0x435210 0x5643210 3 (by decide +kernel)
theorem n03702 : Solved ⟨7,0x44422822110907,4,0x1000101000000000000000000⟩ :=
  smaller 0x4365210 0x5643210 4 (by decide +kernel)
theorem n03703 : Solved ⟨7,0x48422822110907,4,0x1000100000000000000000000⟩ :=
  smaller 0x2641530 0x4365201 5 (by decide +kernel)
theorem n03705 : Solved ⟨8,0x6050422822110907,3,0x0⟩ :=
  smaller 0x62417530 0x4365201 3 (by decide +kernel)
theorem n03704 : Solved ⟨7,0x50422822110907,4,0x1000000000000000000000000⟩ :=
  fork (s:=⟨7,0x50422822110907,4,0x1000000000000000000000000⟩) (includeChild 96 n03705 (noneLeft _)) (by decide +kernel)
theorem n03706 : Solved ⟨7,0x60422822110907,4,0x0⟩ :=
  smaller 0x2416530 0x4365201 3 (by decide +kernel)
theorem n03701 : Solved ⟨6,0x422822110907,5,0x1000101100000000000000000⟩ :=
  fork (s:=⟨6,0x422822110907,5,0x1000101100000000000000000⟩) (includeChild 68 n03702 (includeChild 72 n03703 (includeChild 80 n03704 (includeChild 96 n03706 (noneLeft _))))) (by decide +kernel)
theorem n03709 : Solved ⟨8,0x5048442822110907,3,0x1000000000000000000000000⟩ :=
  smaller 0x43765210 0x5643120 5 (by decide +kernel)
theorem n03710 : Solved ⟨8,0x6048442822110907,3,0x0⟩ :=
  fork (s:=⟨8,0x6048442822110907,3,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n03708 : Solved ⟨7,0x48442822110907,4,0x1000100000000000000000000⟩ :=
  fork (s:=⟨7,0x48442822110907,4,0x1000100000000000000000000⟩) (includeChild 80 n03709 (includeChild 96 n03710 (noneLeft _))) (by decide +kernel)
theorem n03712 : Solved ⟨8,0x6050442822110907,3,0x0⟩ :=
  fork (s:=⟨8,0x6050442822110907,3,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n03711 : Solved ⟨7,0x50442822110907,4,0x1000000000000000000000000⟩ :=
  fork (s:=⟨7,0x50442822110907,4,0x1000000000000000000000000⟩) (includeChild 96 n03712 (noneLeft _)) (by decide +kernel)
theorem n03713 : Solved ⟨7,0x60442822110907,4,0x0⟩ :=
  fork (s:=⟨7,0x60442822110907,4,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n03707 : Solved ⟨6,0x442822110907,5,0x1000101000000000000000000⟩ :=
  fork (s:=⟨6,0x442822110907,5,0x1000101000000000000000000⟩) (includeChild 72 n03708 (includeChild 80 n03711 (includeChild 96 n03713 (noneLeft _)))) (by decide +kernel)
theorem n03716 : Solved ⟨8,0x6050482822110907,3,0x0⟩ :=
  fork (s:=⟨8,0x6050482822110907,3,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n03715 : Solved ⟨7,0x50482822110907,4,0x1000000000000000000000000⟩ :=
  fork (s:=⟨7,0x50482822110907,4,0x1000000000000000000000000⟩) (includeChild 96 n03716 (noneLeft _)) (by decide +kernel)
theorem n03717 : Solved ⟨7,0x60482822110907,4,0x0⟩ :=
  fork (s:=⟨7,0x60482822110907,4,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n03714 : Solved ⟨6,0x482822110907,5,0x1000100000000000000000000⟩ :=
  fork (s:=⟨6,0x482822110907,5,0x1000100000000000000000000⟩) (includeChild 80 n03715 (includeChild 96 n03717 (noneLeft _))) (by decide +kernel)
theorem n03719 : Solved ⟨7,0x60502822110907,4,0x0⟩ :=
  fork (s:=⟨7,0x60502822110907,4,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n03718 : Solved ⟨6,0x502822110907,5,0x1000000000000000000000000⟩ :=
  fork (s:=⟨6,0x502822110907,5,0x1000000000000000000000000⟩) (includeChild 96 n03719 (noneLeft _)) (by decide +kernel)
theorem n03720 : Solved ⟨6,0x602822110907,5,0x0⟩ :=
  fork (s:=⟨6,0x602822110907,5,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n03676 : Solved ⟨5,0x2822110907,6,0x1000101160001000000000000⟩ :=
  fork (s:=⟨5,0x2822110907,6,0x1000101160001000000000000⟩) (includeChild 48 n03677 (includeChild 65 n03700 (includeChild 66 n03701 (includeChild 68 n03707 (includeChild 72 n03714 (includeChild 80 n03718 (includeChild 96 n03720 (noneLeft _)))))))) (by decide +kernel)
theorem n03721 : Solved ⟨5,0x3022110907,6,0x1000101160000000000000000⟩ :=
  smaller 0x43120 0x6534210 4 (by decide +kernel)
theorem n03722 : Solved ⟨5,0x4122110907,6,0x1000101140000000000000000⟩ :=
  smaller 0x34210 0x5643210 3 (by decide +kernel)
theorem n03724 : Solved ⟨6,0x444222110907,5,0x1000101000000000000000000⟩ :=
  smaller 0x354210 0x5643210 4 (by decide +kernel)
theorem n03725 : Solved ⟨6,0x484222110907,5,0x1000100000000000000000000⟩ :=
  smaller 0x354210 0x5643210 4 (by decide +kernel)
theorem n03726 : Solved ⟨6,0x504222110907,5,0x1000000000000000000000000⟩ :=
  smaller 0x354210 0x5643210 4 (by decide +kernel)
theorem n03727 : Solved ⟨6,0x604222110907,5,0x0⟩ :=
  smaller 0x215430 0x4365201 3 (by decide +kernel)
theorem n03723 : Solved ⟨5,0x4222110907,6,0x1000101100000000000000000⟩ :=
  fork (s:=⟨5,0x4222110907,6,0x1000101100000000000000000⟩) (includeChild 68 n03724 (includeChild 72 n03725 (includeChild 80 n03726 (includeChild 96 n03727 (noneLeft _))))) (by decide +kernel)
theorem n03729 : Solved ⟨6,0x484422110907,5,0x1000100000000000000000000⟩ :=
  smaller 0x354210 0x5643120 4 (by decide +kernel)
theorem n03730 : Solved ⟨6,0x504422110907,5,0x1000000000000000000000000⟩ :=
  smaller 0x543120 0x6534210 5 (by decide +kernel)
theorem n03731 : Solved ⟨6,0x604422110907,5,0x0⟩ :=
  fork (s:=⟨6,0x604422110907,5,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n03728 : Solved ⟨5,0x4422110907,6,0x1000101000000000000000000⟩ :=
  fork (s:=⟨5,0x4422110907,6,0x1000101000000000000000000⟩) (includeChild 72 n03729 (includeChild 80 n03730 (includeChild 96 n03731 (noneLeft _)))) (by decide +kernel)
theorem n03734 : Solved ⟨7,0x60504822110907,4,0x0⟩ :=
  fork (s:=⟨7,0x60504822110907,4,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n03733 : Solved ⟨6,0x504822110907,5,0x1000000000000000000000000⟩ :=
  fork (s:=⟨6,0x504822110907,5,0x1000000000000000000000000⟩) (includeChild 96 n03734 (noneLeft _)) (by decide +kernel)
theorem n03735 : Solved ⟨6,0x604822110907,5,0x0⟩ :=
  fork (s:=⟨6,0x604822110907,5,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n03732 : Solved ⟨5,0x4822110907,6,0x1000100000000000000000000⟩ :=
  fork (s:=⟨5,0x4822110907,6,0x1000100000000000000000000⟩) (includeChild 80 n03733 (includeChild 96 n03735 (noneLeft _))) (by decide +kernel)
theorem n03736 : Solved ⟨5,0x5022110907,6,0x1000000000000000000000000⟩ :=
  smaller 0x43120 0x6534210 4 (by decide +kernel)
theorem n03737 : Solved ⟨5,0x6022110907,6,0x0⟩ :=
  fork (s:=⟨5,0x6022110907,6,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n03674 : Solved ⟨4,0x22110907,7,0x1000101160001011000000000⟩ :=
  fork (s:=⟨4,0x22110907,7,0x1000101160001011000000000⟩) (includeChild 36 n03675 (includeChild 40 n03676 (includeChild 48 n03721 (includeChild 65 n03722 (includeChild 66 n03723 (includeChild 68 n03728 (includeChild 72 n03732 (includeChild 80 n03736 (includeChild 96 n03737 (noneLeft _)))))))))) (by decide +kernel)
theorem n03738 : Solved ⟨4,0x24110907,7,0x1000101160001010000000000⟩ :=
  smaller 0x3210 0x6543120 3 (by decide +kernel)
theorem n03741 : Solved ⟨6,0x413028110907,5,0x1000101140000000000000000⟩ :=
  smaller 0x435210 0x5643210 3 (by decide +kernel)
theorem n03742 : Solved ⟨6,0x423028110907,5,0x1000101100000000000000000⟩ :=
  smaller 0x435210 0x5643210 3 (by decide +kernel)
theorem n03743 : Solved ⟨6,0x443028110907,5,0x1000101000000000000000000⟩ :=
  smaller 0x435210 0x5643210 3 (by decide +kernel)
theorem n03746 : Solved ⟨8,0x6050483028110907,3,0x0⟩ :=
  fork (s:=⟨8,0x6050483028110907,3,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n03745 : Solved ⟨7,0x50483028110907,4,0x1000000000000000000000000⟩ :=
  fork (s:=⟨7,0x50483028110907,4,0x1000000000000000000000000⟩) (includeChild 96 n03746 (noneLeft _)) (by decide +kernel)
theorem n03747 : Solved ⟨7,0x60483028110907,4,0x0⟩ :=
  fork (s:=⟨7,0x60483028110907,4,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n03744 : Solved ⟨6,0x483028110907,5,0x1000100000000000000000000⟩ :=
  fork (s:=⟨6,0x483028110907,5,0x1000100000000000000000000⟩) (includeChild 80 n03745 (includeChild 96 n03747 (noneLeft _))) (by decide +kernel)
theorem n03748 : Solved ⟨6,0x503028110907,5,0x1000000000000000000000000⟩ :=
  smaller 0x534120 0x6534210 5 (by decide +kernel)
theorem n03749 : Solved ⟨6,0x603028110907,5,0x0⟩ :=
  fork (s:=⟨6,0x603028110907,5,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n03740 : Solved ⟨5,0x3028110907,6,0x1000101160000000000000000⟩ :=
  fork (s:=⟨5,0x3028110907,6,0x1000101160000000000000000⟩) (includeChild 65 n03741 (includeChild 66 n03742 (includeChild 68 n03743 (includeChild 72 n03744 (includeChild 80 n03748 (includeChild 96 n03749 (noneLeft _))))))) (by decide +kernel)
theorem n03750 : Solved ⟨5,0x4128110907,6,0x1000101140000000000000000⟩ :=
  smaller 0x34210 0x5643210 3 (by decide +kernel)
theorem n03751 : Solved ⟨5,0x4228110907,6,0x1000101100000000000000000⟩ :=
  smaller 0x34210 0x5643210 3 (by decide +kernel)
theorem n03752 : Solved ⟨5,0x4428110907,6,0x1000101000000000000000000⟩ :=
  smaller 0x34210 0x5643210 3 (by decide +kernel)
theorem n03754 : Solved ⟨6,0x504828110907,5,0x1000000000000000000000000⟩ :=
  smaller 0x354210 0x5643210 4 (by decide +kernel)
theorem n03755 : Solved ⟨6,0x604828110907,5,0x0⟩ :=
  fork (s:=⟨6,0x604828110907,5,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n03753 : Solved ⟨5,0x4828110907,6,0x1000100000000000000000000⟩ :=
  fork (s:=⟨5,0x4828110907,6,0x1000100000000000000000000⟩) (includeChild 80 n03754 (includeChild 96 n03755 (noneLeft _))) (by decide +kernel)
theorem n03757 : Solved ⟨6,0x605028110907,5,0x0⟩ :=
  fork (s:=⟨6,0x605028110907,5,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n03756 : Solved ⟨5,0x5028110907,6,0x1000000000000000000000000⟩ :=
  fork (s:=⟨5,0x5028110907,6,0x1000000000000000000000000⟩) (includeChild 96 n03757 (noneLeft _)) (by decide +kernel)
theorem n03758 : Solved ⟨5,0x6028110907,6,0x0⟩ :=
  fork (s:=⟨5,0x6028110907,6,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n03739 : Solved ⟨4,0x28110907,7,0x1000101160001000000000000⟩ :=
  fork (s:=⟨4,0x28110907,7,0x1000101160001000000000000⟩) (includeChild 48 n03740 (includeChild 65 n03750 (includeChild 66 n03751 (includeChild 68 n03752 (includeChild 72 n03753 (includeChild 80 n03756 (includeChild 96 n03758 (noneLeft _)))))))) (by decide +kernel)
theorem n03759 : Solved ⟨4,0x30110907,7,0x1000101160000000000000000⟩ :=
  smaller 0x3120 0x6534210 3 (by decide +kernel)
theorem n03760 : Solved ⟨4,0x41110907,7,0x1000101140000000000000000⟩ :=
  smaller 0x3210 0x5643210 3 (by decide +kernel)
theorem n03761 : Solved ⟨4,0x42110907,7,0x1000101100000000000000000⟩ :=
  smaller 0x3210 0x5643210 3 (by decide +kernel)
theorem n03762 : Solved ⟨4,0x44110907,7,0x1000101000000000000000000⟩ :=
  smaller 0x3210 0x5643210 3 (by decide +kernel)
theorem n03763 : Solved ⟨4,0x48110907,7,0x1000100000000000000000000⟩ :=
  smaller 0x3210 0x5643210 3 (by decide +kernel)
theorem n03764 : Solved ⟨4,0x50110907,7,0x1000000000000000000000000⟩ :=
  smaller 0x3210 0x5643210 3 (by decide +kernel)
theorem n03765 : Solved ⟨4,0x60110907,7,0x0⟩ :=
  fork (s:=⟨4,0x60110907,7,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n03499 : Solved ⟨3,0x110907,8,0x1000101160001011601140000⟩ :=
  fork (s:=⟨3,0x110907,8,0x1000101160001011601140000⟩) (includeChild 18 n03500 (includeChild 20 n03501 (includeChild 24 n03502 (includeChild 33 n03653 (includeChild 34 n03674 (includeChild 36 n03738 (includeChild 40 n03739 (includeChild 48 n03759 (includeChild 65 n03760 (includeChild 66 n03761 (includeChild 68 n03762 (includeChild 72 n03763 (includeChild 80 n03764 (includeChild 96 n03765 (noneLeft _))))))))))))))) (by decide +kernel)
theorem n03767 : Solved ⟨4,0x14120907,7,0x1000101160001011601000000⟩ :=
  smaller 0x1320 0x6534201 2 (by decide +kernel)
theorem n03769 : Solved ⟨5,0x2118120907,6,0x1000101160001011400000000⟩ :=
  smaller 0x32410 0x6453210 2 (by decide +kernel)
theorem n03770 : Solved ⟨5,0x2218120907,6,0x1000101160001011000000000⟩ :=
  smaller 0x43120 0x6534201 4 (by decide +kernel)
theorem n03774 : Solved ⟨8,0x4130282418120907,3,0x1000101140000000000000000⟩ :=
  smaller 0x65473210 0x5643210 4 (by decide +kernel)
theorem n03775 : Solved ⟨8,0x4230282418120907,3,0x1000101100000000000000000⟩ :=
  smaller 0x65473210 0x5643210 4 (by decide +kernel)
theorem n03776 : Solved ⟨8,0x4430282418120907,3,0x1000101000000000000000000⟩ :=
  smaller 0x76325410 0x6453120 7 (by decide +kernel)
theorem n03779 : Solved ⟨10,0x60504830282418120907,1,0x0⟩ :=
  fork (s:=⟨10,0x60504830282418120907,1,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n03778 : Solved ⟨9,0x504830282418120907,2,0x1000000000000000000000000⟩ :=
  fork (s:=⟨9,0x504830282418120907,2,0x1000000000000000000000000⟩) (includeChild 96 n03779 (noneLeft _)) (by decide +kernel)
theorem n03780 : Solved ⟨9,0x604830282418120907,2,0x0⟩ :=
  smaller 0x876325410 0x6453120 8 (by decide +kernel)
theorem n03777 : Solved ⟨8,0x4830282418120907,3,0x1000100000000000000000000⟩ :=
  fork (s:=⟨8,0x4830282418120907,3,0x1000100000000000000000000⟩) (includeChild 80 n03778 (includeChild 96 n03780 (noneLeft _))) (by decide +kernel)
theorem n03781 : Solved ⟨8,0x5030282418120907,3,0x1000000000000000000000000⟩ :=
  smaller 0x75643120 0x6534201 7 (by decide +kernel)
theorem n03782 : Solved ⟨8,0x6030282418120907,3,0x0⟩ :=
  smaller 0x76325410 0x6453120 7 (by decide +kernel)
theorem n03773 : Solved ⟨7,0x30282418120907,4,0x1000101160000000000000000⟩ :=
  fork (s:=⟨7,0x30282418120907,4,0x1000101160000000000000000⟩) (includeChild 65 n03774 (includeChild 66 n03775 (includeChild 68 n03776 (includeChild 72 n03777 (includeChild 80 n03781 (includeChild 96 n03782 (noneLeft _))))))) (by decide +kernel)
theorem n03783 : Solved ⟨7,0x41282418120907,4,0x1000101140000000000000000⟩ :=
  smaller 0x5463210 0x5643210 4 (by decide +kernel)
theorem n03784 : Solved ⟨7,0x42282418120907,4,0x1000101100000000000000000⟩ :=
  smaller 0x5463210 0x5643210 4 (by decide +kernel)
theorem n03785 : Solved ⟨7,0x44282418120907,4,0x1000101000000000000000000⟩ :=
  smaller 0x6325410 0x6453120 6 (by decide +kernel)
theorem n03788 : Solved ⟨9,0x605048282418120907,2,0x0⟩ :=
  fork (s:=⟨9,0x605048282418120907,2,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n03787 : Solved ⟨8,0x5048282418120907,3,0x1000000000000000000000000⟩ :=
  fork (s:=⟨8,0x5048282418120907,3,0x1000000000000000000000000⟩) (includeChild 96 n03788 (noneLeft _)) (by decide +kernel)
theorem n03789 : Solved ⟨8,0x6048282418120907,3,0x0⟩ :=
  smaller 0x76325410 0x6453120 7 (by decide +kernel)
theorem n03786 : Solved ⟨7,0x48282418120907,4,0x1000100000000000000000000⟩ :=
  fork (s:=⟨7,0x48282418120907,4,0x1000100000000000000000000⟩) (includeChild 80 n03787 (includeChild 96 n03789 (noneLeft _))) (by decide +kernel)
theorem n03791 : Solved ⟨8,0x6050282418120907,3,0x0⟩ :=
  fork (s:=⟨8,0x6050282418120907,3,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n03790 : Solved ⟨7,0x50282418120907,4,0x1000000000000000000000000⟩ :=
  fork (s:=⟨7,0x50282418120907,4,0x1000000000000000000000000⟩) (includeChild 96 n03791 (noneLeft _)) (by decide +kernel)
theorem n03792 : Solved ⟨7,0x60282418120907,4,0x0⟩ :=
  smaller 0x6325410 0x6453120 6 (by decide +kernel)
theorem n03772 : Solved ⟨6,0x282418120907,5,0x1000101160001000000000000⟩ :=
  fork (s:=⟨6,0x282418120907,5,0x1000101160001000000000000⟩) (includeChild 48 n03773 (includeChild 65 n03783 (includeChild 66 n03784 (includeChild 68 n03785 (includeChild 72 n03786 (includeChild 80 n03790 (includeChild 96 n03792 (noneLeft _)))))))) (by decide +kernel)
theorem n03793 : Solved ⟨6,0x302418120907,5,0x1000101160000000000000000⟩ :=
  smaller 0x543120 0x6534201 5 (by decide +kernel)
theorem n03794 : Solved ⟨6,0x412418120907,5,0x1000101140000000000000000⟩ :=
  smaller 0x453210 0x5643210 4 (by decide +kernel)
theorem n03795 : Solved ⟨6,0x422418120907,5,0x1000101100000000000000000⟩ :=
  smaller 0x453210 0x5643210 4 (by decide +kernel)
theorem n03796 : Solved ⟨6,0x442418120907,5,0x1000101000000000000000000⟩ :=
  smaller 0x321540 0x4365102 2 (by decide +kernel)
theorem n03799 : Solved ⟨8,0x6050482418120907,3,0x0⟩ :=
  fork (s:=⟨8,0x6050482418120907,3,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n03798 : Solved ⟨7,0x50482418120907,4,0x1000000000000000000000000⟩ :=
  fork (s:=⟨7,0x50482418120907,4,0x1000000000000000000000000⟩) (includeChild 96 n03799 (noneLeft _)) (by decide +kernel)
theorem n03800 : Solved ⟨7,0x60482418120907,4,0x0⟩ :=
  fork (s:=⟨7,0x60482418120907,4,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n03797 : Solved ⟨6,0x482418120907,5,0x1000100000000000000000000⟩ :=
  fork (s:=⟨6,0x482418120907,5,0x1000100000000000000000000⟩) (includeChild 80 n03798 (includeChild 96 n03800 (noneLeft _))) (by decide +kernel)
theorem n03801 : Solved ⟨6,0x502418120907,5,0x1000000000000000000000000⟩ :=
  smaller 0x543120 0x6534201 5 (by decide +kernel)
theorem n03802 : Solved ⟨6,0x602418120907,5,0x0⟩ :=
  fork (s:=⟨6,0x602418120907,5,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n03771 : Solved ⟨5,0x2418120907,6,0x1000101160001010000000000⟩ :=
  fork (s:=⟨5,0x2418120907,6,0x1000101160001010000000000⟩) (includeChild 40 n03772 (includeChild 48 n03793 (includeChild 65 n03794 (includeChild 66 n03795 (includeChild 68 n03796 (includeChild 72 n03797 (includeChild 80 n03801 (includeChild 96 n03802 (noneLeft _))))))))) (by decide +kernel)
theorem n03805 : Solved ⟨7,0x41302818120907,4,0x1000101140000000000000000⟩ :=
  smaller 0x5463210 0x5643210 4 (by decide +kernel)
theorem n03806 : Solved ⟨7,0x42302818120907,4,0x1000101100000000000000000⟩ :=
  smaller 0x5463210 0x5643210 4 (by decide +kernel)
theorem n03807 : Solved ⟨7,0x44302818120907,4,0x1000101000000000000000000⟩ :=
  smaller 0x5463210 0x5643210 4 (by decide +kernel)
theorem n03810 : Solved ⟨9,0x605048302818120907,2,0x0⟩ :=
  fork (s:=⟨9,0x605048302818120907,2,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n03809 : Solved ⟨8,0x5048302818120907,3,0x1000000000000000000000000⟩ :=
  fork (s:=⟨8,0x5048302818120907,3,0x1000000000000000000000000⟩) (includeChild 96 n03810 (noneLeft _)) (by decide +kernel)
theorem n03811 : Solved ⟨8,0x6048302818120907,3,0x0⟩ :=
  fork (s:=⟨8,0x6048302818120907,3,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n03808 : Solved ⟨7,0x48302818120907,4,0x1000100000000000000000000⟩ :=
  fork (s:=⟨7,0x48302818120907,4,0x1000100000000000000000000⟩) (includeChild 80 n03809 (includeChild 96 n03811 (noneLeft _))) (by decide +kernel)
theorem n03812 : Solved ⟨7,0x50302818120907,4,0x1000000000000000000000000⟩ :=
  smaller 0x6453120 0x6534201 6 (by decide +kernel)
theorem n03813 : Solved ⟨7,0x60302818120907,4,0x0⟩ :=
  fork (s:=⟨7,0x60302818120907,4,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n03804 : Solved ⟨6,0x302818120907,5,0x1000101160000000000000000⟩ :=
  fork (s:=⟨6,0x302818120907,5,0x1000101160000000000000000⟩) (includeChild 65 n03805 (includeChild 66 n03806 (includeChild 68 n03807 (includeChild 72 n03808 (includeChild 80 n03812 (includeChild 96 n03813 (noneLeft _))))))) (by decide +kernel)
theorem n03814 : Solved ⟨6,0x412818120907,5,0x1000101140000000000000000⟩ :=
  smaller 0x453210 0x5643210 4 (by decide +kernel)
theorem n03815 : Solved ⟨6,0x422818120907,5,0x1000101100000000000000000⟩ :=
  smaller 0x453210 0x5643210 4 (by decide +kernel)
theorem n03816 : Solved ⟨6,0x442818120907,5,0x1000101000000000000000000⟩ :=
  smaller 0x453210 0x5643210 4 (by decide +kernel)
theorem n03818 : Solved ⟨7,0x50482818120907,4,0x1000000000000000000000000⟩ :=
  smaller 0x4653210 0x5643210 5 (by decide +kernel)
theorem n03819 : Solved ⟨7,0x60482818120907,4,0x0⟩ :=
  fork (s:=⟨7,0x60482818120907,4,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n03817 : Solved ⟨6,0x482818120907,5,0x1000100000000000000000000⟩ :=
  fork (s:=⟨6,0x482818120907,5,0x1000100000000000000000000⟩) (includeChild 80 n03818 (includeChild 96 n03819 (noneLeft _))) (by decide +kernel)
theorem n03821 : Solved ⟨7,0x60502818120907,4,0x0⟩ :=
  fork (s:=⟨7,0x60502818120907,4,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n03820 : Solved ⟨6,0x502818120907,5,0x1000000000000000000000000⟩ :=
  fork (s:=⟨6,0x502818120907,5,0x1000000000000000000000000⟩) (includeChild 96 n03821 (noneLeft _)) (by decide +kernel)
theorem n03822 : Solved ⟨6,0x602818120907,5,0x0⟩ :=
  fork (s:=⟨6,0x602818120907,5,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n03803 : Solved ⟨5,0x2818120907,6,0x1000101160001000000000000⟩ :=
  fork (s:=⟨5,0x2818120907,6,0x1000101160001000000000000⟩) (includeChild 48 n03804 (includeChild 65 n03814 (includeChild 66 n03815 (includeChild 68 n03816 (includeChild 72 n03817 (includeChild 80 n03820 (includeChild 96 n03822 (noneLeft _)))))))) (by decide +kernel)
theorem n03823 : Solved ⟨5,0x3018120907,6,0x1000101160000000000000000⟩ :=
  smaller 0x43120 0x6534201 4 (by decide +kernel)
theorem n03824 : Solved ⟨5,0x4118120907,6,0x1000101140000000000000000⟩ :=
  smaller 0x43210 0x5643210 4 (by decide +kernel)
theorem n03825 : Solved ⟨5,0x4218120907,6,0x1000101100000000000000000⟩ :=
  smaller 0x43210 0x5643210 4 (by decide +kernel)
theorem n03826 : Solved ⟨5,0x4418120907,6,0x1000101000000000000000000⟩ :=
  smaller 0x43210 0x5643210 4 (by decide +kernel)
theorem n03827 : Solved ⟨5,0x4818120907,6,0x1000100000000000000000000⟩ :=
  smaller 0x43210 0x5643210 4 (by decide +kernel)
theorem n03828 : Solved ⟨5,0x5018120907,6,0x1000000000000000000000000⟩ :=
  smaller 0x43210 0x5643210 4 (by decide +kernel)
theorem n03829 : Solved ⟨5,0x6018120907,6,0x0⟩ :=
  fork (s:=⟨5,0x6018120907,6,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n03768 : Solved ⟨4,0x18120907,7,0x1000101160001011600000000⟩ :=
  fork (s:=⟨4,0x18120907,7,0x1000101160001011600000000⟩) (includeChild 33 n03769 (includeChild 34 n03770 (includeChild 36 n03771 (includeChild 40 n03803 (includeChild 48 n03823 (includeChild 65 n03824 (includeChild 66 n03825 (includeChild 68 n03826 (includeChild 72 n03827 (includeChild 80 n03828 (includeChild 96 n03829 (noneLeft _)))))))))))) (by decide +kernel)
theorem n03830 : Solved ⟨4,0x21120907,7,0x1000101160001011400000000⟩ :=
  smaller 0x2310 0x6453210 2 (by decide +kernel)
theorem n03831 : Solved ⟨4,0x22120907,7,0x1000101160001011000000000⟩ :=
  smaller 0x3120 0x6534201 3 (by decide +kernel)
theorem n03833 : Solved ⟨5,0x2824120907,6,0x1000101160001000000000000⟩ :=
  smaller 0x24310 0x6453120 3 (by decide +kernel)
theorem n03834 : Solved ⟨5,0x3024120907,6,0x1000101160000000000000000⟩ :=
  smaller 0x43120 0x6534201 4 (by decide +kernel)
theorem n03835 : Solved ⟨5,0x4124120907,6,0x1000101140000000000000000⟩ :=
  smaller 0x34210 0x5643210 3 (by decide +kernel)
theorem n03836 : Solved ⟨5,0x4224120907,6,0x1000101100000000000000000⟩ :=
  smaller 0x34210 0x5643210 3 (by decide +kernel)
theorem n03837 : Solved ⟨5,0x4424120907,6,0x1000101000000000000000000⟩ :=
  smaller 0x42310 0x6453120 4 (by decide +kernel)
theorem n03840 : Solved ⟨7,0x60504824120907,4,0x0⟩ :=
  fork (s:=⟨7,0x60504824120907,4,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n03839 : Solved ⟨6,0x504824120907,5,0x1000000000000000000000000⟩ :=
  fork (s:=⟨6,0x504824120907,5,0x1000000000000000000000000⟩) (includeChild 96 n03840 (noneLeft _)) (by decide +kernel)
theorem n03841 : Solved ⟨6,0x604824120907,5,0x0⟩ :=
  smaller 0x542310 0x6453120 5 (by decide +kernel)
theorem n03838 : Solved ⟨5,0x4824120907,6,0x1000100000000000000000000⟩ :=
  fork (s:=⟨5,0x4824120907,6,0x1000100000000000000000000⟩) (includeChild 80 n03839 (includeChild 96 n03841 (noneLeft _))) (by decide +kernel)
theorem n03842 : Solved ⟨5,0x5024120907,6,0x1000000000000000000000000⟩ :=
  smaller 0x43120 0x6534201 4 (by decide +kernel)
theorem n03843 : Solved ⟨5,0x6024120907,6,0x0⟩ :=
  smaller 0x42310 0x6453120 4 (by decide +kernel)
theorem n03832 : Solved ⟨4,0x24120907,7,0x1000101160001010000000000⟩ :=
  fork (s:=⟨4,0x24120907,7,0x1000101160001010000000000⟩) (includeChild 40 n03833 (includeChild 48 n03834 (includeChild 65 n03835 (includeChild 66 n03836 (includeChild 68 n03837 (includeChild 72 n03838 (includeChild 80 n03842 (includeChild 96 n03843 (noneLeft _))))))))) (by decide +kernel)
theorem n03846 : Solved ⟨6,0x413028120907,5,0x1000101140000000000000000⟩ :=
  smaller 0x435210 0x5643210 3 (by decide +kernel)
theorem n03847 : Solved ⟨6,0x423028120907,5,0x1000101100000000000000000⟩ :=
  smaller 0x435210 0x5643210 3 (by decide +kernel)
theorem n03848 : Solved ⟨6,0x443028120907,5,0x1000101000000000000000000⟩ :=
  smaller 0x435210 0x5643210 3 (by decide +kernel)
theorem n03851 : Solved ⟨8,0x6050483028120907,3,0x0⟩ :=
  fork (s:=⟨8,0x6050483028120907,3,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n03850 : Solved ⟨7,0x50483028120907,4,0x1000000000000000000000000⟩ :=
  fork (s:=⟨7,0x50483028120907,4,0x1000000000000000000000000⟩) (includeChild 96 n03851 (noneLeft _)) (by decide +kernel)
theorem n03852 : Solved ⟨7,0x60483028120907,4,0x0⟩ :=
  fork (s:=⟨7,0x60483028120907,4,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n03849 : Solved ⟨6,0x483028120907,5,0x1000100000000000000000000⟩ :=
  fork (s:=⟨6,0x483028120907,5,0x1000100000000000000000000⟩) (includeChild 80 n03850 (includeChild 96 n03852 (noneLeft _))) (by decide +kernel)
theorem n03853 : Solved ⟨6,0x503028120907,5,0x1000000000000000000000000⟩ :=
  smaller 0x534120 0x6534201 5 (by decide +kernel)
theorem n03854 : Solved ⟨6,0x603028120907,5,0x0⟩ :=
  fork (s:=⟨6,0x603028120907,5,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n03845 : Solved ⟨5,0x3028120907,6,0x1000101160000000000000000⟩ :=
  fork (s:=⟨5,0x3028120907,6,0x1000101160000000000000000⟩) (includeChild 65 n03846 (includeChild 66 n03847 (includeChild 68 n03848 (includeChild 72 n03849 (includeChild 80 n03853 (includeChild 96 n03854 (noneLeft _))))))) (by decide +kernel)
theorem n03855 : Solved ⟨5,0x4128120907,6,0x1000101140000000000000000⟩ :=
  smaller 0x34210 0x5643210 3 (by decide +kernel)
theorem n03856 : Solved ⟨5,0x4228120907,6,0x1000101100000000000000000⟩ :=
  smaller 0x34210 0x5643210 3 (by decide +kernel)
theorem n03857 : Solved ⟨5,0x4428120907,6,0x1000101000000000000000000⟩ :=
  smaller 0x34210 0x5643210 3 (by decide +kernel)
theorem n03859 : Solved ⟨6,0x504828120907,5,0x1000000000000000000000000⟩ :=
  smaller 0x354210 0x5643210 4 (by decide +kernel)
theorem n03860 : Solved ⟨6,0x604828120907,5,0x0⟩ :=
  fork (s:=⟨6,0x604828120907,5,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n03858 : Solved ⟨5,0x4828120907,6,0x1000100000000000000000000⟩ :=
  fork (s:=⟨5,0x4828120907,6,0x1000100000000000000000000⟩) (includeChild 80 n03859 (includeChild 96 n03860 (noneLeft _))) (by decide +kernel)
theorem n03862 : Solved ⟨6,0x605028120907,5,0x0⟩ :=
  fork (s:=⟨6,0x605028120907,5,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n03861 : Solved ⟨5,0x5028120907,6,0x1000000000000000000000000⟩ :=
  fork (s:=⟨5,0x5028120907,6,0x1000000000000000000000000⟩) (includeChild 96 n03862 (noneLeft _)) (by decide +kernel)
theorem n03863 : Solved ⟨5,0x6028120907,6,0x0⟩ :=
  fork (s:=⟨5,0x6028120907,6,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n03844 : Solved ⟨4,0x28120907,7,0x1000101160001000000000000⟩ :=
  fork (s:=⟨4,0x28120907,7,0x1000101160001000000000000⟩) (includeChild 48 n03845 (includeChild 65 n03855 (includeChild 66 n03856 (includeChild 68 n03857 (includeChild 72 n03858 (includeChild 80 n03861 (includeChild 96 n03863 (noneLeft _)))))))) (by decide +kernel)
theorem n03864 : Solved ⟨4,0x30120907,7,0x1000101160000000000000000⟩ :=
  smaller 0x3120 0x6534201 3 (by decide +kernel)
theorem n03865 : Solved ⟨4,0x41120907,7,0x1000101140000000000000000⟩ :=
  smaller 0x3210 0x5643210 3 (by decide +kernel)
theorem n03866 : Solved ⟨4,0x42120907,7,0x1000101100000000000000000⟩ :=
  smaller 0x3210 0x5643210 3 (by decide +kernel)
theorem n03867 : Solved ⟨4,0x44120907,7,0x1000101000000000000000000⟩ :=
  smaller 0x3210 0x5643210 3 (by decide +kernel)
theorem n03868 : Solved ⟨4,0x48120907,7,0x1000100000000000000000000⟩ :=
  smaller 0x3210 0x5643210 3 (by decide +kernel)
theorem n03869 : Solved ⟨4,0x50120907,7,0x1000000000000000000000000⟩ :=
  smaller 0x3210 0x5643210 3 (by decide +kernel)
theorem n03870 : Solved ⟨4,0x60120907,7,0x0⟩ :=
  fork (s:=⟨4,0x60120907,7,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n03766 : Solved ⟨3,0x120907,8,0x1000101160001011601100000⟩ :=
  fork (s:=⟨3,0x120907,8,0x1000101160001011601100000⟩) (includeChild 20 n03767 (includeChild 24 n03768 (includeChild 33 n03830 (includeChild 34 n03831 (includeChild 36 n03832 (includeChild 40 n03844 (includeChild 48 n03864 (includeChild 65 n03865 (includeChild 66 n03866 (includeChild 68 n03867 (includeChild 72 n03868 (includeChild 80 n03869 (includeChild 96 n03870 (noneLeft _)))))))))))))) (by decide +kernel)
theorem n03871 : Solved ⟨3,0x140907,8,0x1000101160001011601000000⟩ :=
  smaller 0x210 0x6543120 2 (by decide +kernel)
theorem n03873 : Solved ⟨4,0x21180907,7,0x1000101160001011400000000⟩ :=
  smaller 0x2310 0x6453210 2 (by decide +kernel)
theorem n03874 : Solved ⟨4,0x22180907,7,0x1000101160001011000000000⟩ :=
  smaller 0x2310 0x6453210 2 (by decide +kernel)
theorem n03875 : Solved ⟨4,0x24180907,7,0x1000101160001010000000000⟩ :=
  smaller 0x2310 0x6453210 2 (by decide +kernel)
theorem n03878 : Solved ⟨6,0x413028180907,5,0x1000101140000000000000000⟩ :=
  smaller 0x435210 0x5643210 3 (by decide +kernel)
theorem n03879 : Solved ⟨6,0x423028180907,5,0x1000101100000000000000000⟩ :=
  smaller 0x435210 0x5643210 3 (by decide +kernel)
theorem n03880 : Solved ⟨6,0x443028180907,5,0x1000101000000000000000000⟩ :=
  smaller 0x435210 0x5643210 3 (by decide +kernel)
theorem n03883 : Solved ⟨8,0x6050483028180907,3,0x0⟩ :=
  fork (s:=⟨8,0x6050483028180907,3,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n03882 : Solved ⟨7,0x50483028180907,4,0x1000000000000000000000000⟩ :=
  fork (s:=⟨7,0x50483028180907,4,0x1000000000000000000000000⟩) (includeChild 96 n03883 (noneLeft _)) (by decide +kernel)
theorem n03884 : Solved ⟨7,0x60483028180907,4,0x0⟩ :=
  smaller 0x6542310 0x6453210 6 (by decide +kernel)
theorem n03881 : Solved ⟨6,0x483028180907,5,0x1000100000000000000000000⟩ :=
  fork (s:=⟨6,0x483028180907,5,0x1000100000000000000000000⟩) (includeChild 80 n03882 (includeChild 96 n03884 (noneLeft _))) (by decide +kernel)
theorem n03886 : Solved ⟨7,0x60503028180907,4,0x0⟩ :=
  fork (s:=⟨7,0x60503028180907,4,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n03885 : Solved ⟨6,0x503028180907,5,0x1000000000000000000000000⟩ :=
  fork (s:=⟨6,0x503028180907,5,0x1000000000000000000000000⟩) (includeChild 96 n03886 (noneLeft _)) (by decide +kernel)
theorem n03887 : Solved ⟨6,0x603028180907,5,0x0⟩ :=
  smaller 0x542310 0x6453210 5 (by decide +kernel)
theorem n03877 : Solved ⟨5,0x3028180907,6,0x1000101160000000000000000⟩ :=
  fork (s:=⟨5,0x3028180907,6,0x1000101160000000000000000⟩) (includeChild 65 n03878 (includeChild 66 n03879 (includeChild 68 n03880 (includeChild 72 n03881 (includeChild 80 n03885 (includeChild 96 n03887 (noneLeft _))))))) (by decide +kernel)
theorem n03888 : Solved ⟨5,0x4128180907,6,0x1000101140000000000000000⟩ :=
  smaller 0x34210 0x5643210 3 (by decide +kernel)
theorem n03889 : Solved ⟨5,0x4228180907,6,0x1000101100000000000000000⟩ :=
  smaller 0x34210 0x5643210 3 (by decide +kernel)
theorem n03890 : Solved ⟨5,0x4428180907,6,0x1000101000000000000000000⟩ :=
  smaller 0x34210 0x5643210 3 (by decide +kernel)
theorem n03892 : Solved ⟨6,0x504828180907,5,0x1000000000000000000000000⟩ :=
  smaller 0x354210 0x5643210 4 (by decide +kernel)
theorem n03893 : Solved ⟨6,0x604828180907,5,0x0⟩ :=
  smaller 0x542310 0x6453210 5 (by decide +kernel)
theorem n03891 : Solved ⟨5,0x4828180907,6,0x1000100000000000000000000⟩ :=
  fork (s:=⟨5,0x4828180907,6,0x1000100000000000000000000⟩) (includeChild 80 n03892 (includeChild 96 n03893 (noneLeft _))) (by decide +kernel)
theorem n03895 : Solved ⟨6,0x605028180907,5,0x0⟩ :=
  fork (s:=⟨6,0x605028180907,5,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n03894 : Solved ⟨5,0x5028180907,6,0x1000000000000000000000000⟩ :=
  fork (s:=⟨5,0x5028180907,6,0x1000000000000000000000000⟩) (includeChild 96 n03895 (noneLeft _)) (by decide +kernel)
theorem n03896 : Solved ⟨5,0x6028180907,6,0x0⟩ :=
  smaller 0x42310 0x6453210 4 (by decide +kernel)
theorem n03876 : Solved ⟨4,0x28180907,7,0x1000101160001000000000000⟩ :=
  fork (s:=⟨4,0x28180907,7,0x1000101160001000000000000⟩) (includeChild 48 n03877 (includeChild 65 n03888 (includeChild 66 n03889 (includeChild 68 n03890 (includeChild 72 n03891 (includeChild 80 n03894 (includeChild 96 n03896 (noneLeft _)))))))) (by decide +kernel)
theorem n03898 : Solved ⟨5,0x4130180907,6,0x1000101140000000000000000⟩ :=
  smaller 0x34210 0x5643210 3 (by decide +kernel)
theorem n03899 : Solved ⟨5,0x4230180907,6,0x1000101100000000000000000⟩ :=
  smaller 0x34210 0x5643210 3 (by decide +kernel)
theorem n03900 : Solved ⟨5,0x4430180907,6,0x1000101000000000000000000⟩ :=
  smaller 0x34210 0x5643210 3 (by decide +kernel)
theorem n03901 : Solved ⟨5,0x4830180907,6,0x1000100000000000000000000⟩ :=
  smaller 0x34210 0x5643210 3 (by decide +kernel)
theorem n03903 : Solved ⟨6,0x605030180907,5,0x0⟩ :=
  fork (s:=⟨6,0x605030180907,5,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n03902 : Solved ⟨5,0x5030180907,6,0x1000000000000000000000000⟩ :=
  fork (s:=⟨5,0x5030180907,6,0x1000000000000000000000000⟩) (includeChild 96 n03903 (noneLeft _)) (by decide +kernel)
theorem n03904 : Solved ⟨5,0x6030180907,6,0x0⟩ :=
  fork (s:=⟨5,0x6030180907,6,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n03897 : Solved ⟨4,0x30180907,7,0x1000101160000000000000000⟩ :=
  fork (s:=⟨4,0x30180907,7,0x1000101160000000000000000⟩) (includeChild 65 n03898 (includeChild 66 n03899 (includeChild 68 n03900 (includeChild 72 n03901 (includeChild 80 n03902 (includeChild 96 n03904 (noneLeft _))))))) (by decide +kernel)
theorem n03905 : Solved ⟨4,0x41180907,7,0x1000101140000000000000000⟩ :=
  smaller 0x3210 0x5643210 3 (by decide +kernel)
theorem n03906 : Solved ⟨4,0x42180907,7,0x1000101100000000000000000⟩ :=
  smaller 0x3210 0x5643210 3 (by decide +kernel)
theorem n03907 : Solved ⟨4,0x44180907,7,0x1000101000000000000000000⟩ :=
  smaller 0x3210 0x5643210 3 (by decide +kernel)
theorem n03908 : Solved ⟨4,0x48180907,7,0x1000100000000000000000000⟩ :=
  smaller 0x3210 0x5643210 3 (by decide +kernel)
theorem n03909 : Solved ⟨4,0x50180907,7,0x1000000000000000000000000⟩ :=
  smaller 0x3210 0x5643210 3 (by decide +kernel)
theorem n03910 : Solved ⟨4,0x60180907,7,0x0⟩ :=
  fork (s:=⟨4,0x60180907,7,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n03872 : Solved ⟨3,0x180907,8,0x1000101160001011600000000⟩ :=
  fork (s:=⟨3,0x180907,8,0x1000101160001011600000000⟩) (includeChild 33 n03873 (includeChild 34 n03874 (includeChild 36 n03875 (includeChild 40 n03876 (includeChild 48 n03897 (includeChild 65 n03905 (includeChild 66 n03906 (includeChild 68 n03907 (includeChild 72 n03908 (includeChild 80 n03909 (includeChild 96 n03910 (noneLeft _)))))))))))) (by decide +kernel)
theorem n03911 : Solved ⟨3,0x210907,8,0x1000101160001011400000000⟩ :=
  smaller 0x210 0x6453210 2 (by decide +kernel)
theorem n03912 : Solved ⟨3,0x220907,8,0x1000101160001011000000000⟩ :=
  smaller 0x210 0x6453210 2 (by decide +kernel)
theorem n03913 : Solved ⟨3,0x240907,8,0x1000101160001010000000000⟩ :=
  smaller 0x210 0x6453210 2 (by decide +kernel)
theorem n03914 : Solved ⟨3,0x280907,8,0x1000101160001000000000000⟩ :=
  smaller 0x210 0x6453210 2 (by decide +kernel)
theorem n03916 : Solved ⟨4,0x41300907,7,0x1000101140000000000000000⟩ :=
  smaller 0x2310 0x5643210 2 (by decide +kernel)
theorem n03917 : Solved ⟨4,0x42300907,7,0x1000101100000000000000000⟩ :=
  smaller 0x2310 0x5643210 2 (by decide +kernel)
theorem n03918 : Solved ⟨4,0x44300907,7,0x1000101000000000000000000⟩ :=
  smaller 0x2310 0x5643210 2 (by decide +kernel)
theorem n03919 : Solved ⟨4,0x48300907,7,0x1000100000000000000000000⟩ :=
  smaller 0x2310 0x5643210 2 (by decide +kernel)
theorem n03921 : Solved ⟨5,0x6050300907,6,0x0⟩ :=
  fork (s:=⟨5,0x6050300907,6,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n03920 : Solved ⟨4,0x50300907,7,0x1000000000000000000000000⟩ :=
  fork (s:=⟨4,0x50300907,7,0x1000000000000000000000000⟩) (includeChild 96 n03921 (noneLeft _)) (by decide +kernel)
theorem n03922 : Solved ⟨4,0x60300907,7,0x0⟩ :=
  smaller 0x3210 0x6453210 3 (by decide +kernel)
theorem n03915 : Solved ⟨3,0x300907,8,0x1000101160000000000000000⟩ :=
  fork (s:=⟨3,0x300907,8,0x1000101160000000000000000⟩) (includeChild 65 n03916 (includeChild 66 n03917 (includeChild 68 n03918 (includeChild 72 n03919 (includeChild 80 n03920 (includeChild 96 n03922 (noneLeft _))))))) (by decide +kernel)
theorem n03923 : Solved ⟨3,0x410907,8,0x1000101140000000000000000⟩ :=
  smaller 0x210 0x5643210 2 (by decide +kernel)
theorem n03924 : Solved ⟨3,0x420907,8,0x1000101100000000000000000⟩ :=
  smaller 0x210 0x5643210 2 (by decide +kernel)
theorem n03925 : Solved ⟨3,0x440907,8,0x1000101000000000000000000⟩ :=
  smaller 0x210 0x5643210 2 (by decide +kernel)
theorem n03926 : Solved ⟨3,0x480907,8,0x1000100000000000000000000⟩ :=
  smaller 0x210 0x5643210 2 (by decide +kernel)
theorem n03927 : Solved ⟨3,0x500907,8,0x1000000000000000000000000⟩ :=
  smaller 0x210 0x5643210 2 (by decide +kernel)
theorem n03928 : Solved ⟨3,0x600907,8,0x0⟩ :=
  smaller 0x210 0x6453210 2 (by decide +kernel)
theorem n03929 : Solved ⟨2,0xa07,9,0x1000101160001011601161000⟩ :=
  smaller 0x10 0x6543201 1 (by decide +kernel)
theorem n03930 : Solved ⟨2,0xc07,9,0x1000101160001011601160000⟩ :=
  smaller 0x10 0x6543120 1 (by decide +kernel)
theorem n03931 : Solved ⟨2,0x1107,9,0x1000101160001011601140000⟩ :=
  smaller 0x10 0x6534210 1 (by decide +kernel)
theorem n03932 : Solved ⟨2,0x1207,9,0x1000101160001011601100000⟩ :=
  smaller 0x10 0x6534210 1 (by decide +kernel)
theorem n03933 : Solved ⟨2,0x1407,9,0x1000101160001011601000000⟩ :=
  smaller 0x10 0x6534210 1 (by decide +kernel)
end Prism.Frontier
end

section
set_option genInjectivity false
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 16384
namespace Prism.Frontier
theorem n03935 : Solved ⟨3,0x211807,8,0x1000101160001011400000000⟩ :=
  smaller 0x120 0x6453210 1 (by decide +kernel)
theorem n03936 : Solved ⟨3,0x221807,8,0x1000101160001011000000000⟩ :=
  smaller 0x120 0x6453210 1 (by decide +kernel)
theorem n03937 : Solved ⟨3,0x241807,8,0x1000101160001010000000000⟩ :=
  smaller 0x120 0x6453210 1 (by decide +kernel)
theorem n03940 : Solved ⟨5,0x4130281807,6,0x1000101140000000000000000⟩ :=
  smaller 0x32410 0x5643210 2 (by decide +kernel)
theorem n03941 : Solved ⟨5,0x4230281807,6,0x1000101100000000000000000⟩ :=
  smaller 0x32410 0x5643210 2 (by decide +kernel)
theorem n03942 : Solved ⟨5,0x4430281807,6,0x1000101000000000000000000⟩ :=
  smaller 0x32410 0x5643210 2 (by decide +kernel)
theorem n03945 : Solved ⟨7,0x60504830281807,4,0x0⟩ :=
  fork (s:=⟨7,0x60504830281807,4,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n03944 : Solved ⟨6,0x504830281807,5,0x1000000000000000000000000⟩ :=
  fork (s:=⟨6,0x504830281807,5,0x1000000000000000000000000⟩) (includeChild 96 n03945 (noneLeft _)) (by decide +kernel)
theorem n03946 : Solved ⟨6,0x604830281807,5,0x0⟩ :=
  smaller 0x543120 0x6453210 5 (by decide +kernel)
theorem n03943 : Solved ⟨5,0x4830281807,6,0x1000100000000000000000000⟩ :=
  fork (s:=⟨5,0x4830281807,6,0x1000100000000000000000000⟩) (includeChild 80 n03944 (includeChild 96 n03946 (noneLeft _))) (by decide +kernel)
theorem n03947 : Solved ⟨5,0x5030281807,6,0x1000000000000000000000000⟩ :=
  smaller 0x42310 0x6534210 4 (by decide +kernel)
theorem n03948 : Solved ⟨5,0x6030281807,6,0x0⟩ :=
  smaller 0x43120 0x6453210 4 (by decide +kernel)
theorem n03939 : Solved ⟨4,0x30281807,7,0x1000101160000000000000000⟩ :=
  fork (s:=⟨4,0x30281807,7,0x1000101160000000000000000⟩) (includeChild 65 n03940 (includeChild 66 n03941 (includeChild 68 n03942 (includeChild 72 n03943 (includeChild 80 n03947 (includeChild 96 n03948 (noneLeft _))))))) (by decide +kernel)
theorem n03949 : Solved ⟨4,0x41281807,7,0x1000101140000000000000000⟩ :=
  smaller 0x2310 0x5643210 2 (by decide +kernel)
theorem n03950 : Solved ⟨4,0x42281807,7,0x1000101100000000000000000⟩ :=
  smaller 0x2310 0x5643210 2 (by decide +kernel)
theorem n03951 : Solved ⟨4,0x44281807,7,0x1000101000000000000000000⟩ :=
  smaller 0x2310 0x5643210 2 (by decide +kernel)
theorem n03953 : Solved ⟨5,0x5048281807,6,0x1000000000000000000000000⟩ :=
  smaller 0x24310 0x5643210 3 (by decide +kernel)
theorem n03954 : Solved ⟨5,0x6048281807,6,0x0⟩ :=
  smaller 0x43120 0x6453210 4 (by decide +kernel)
theorem n03952 : Solved ⟨4,0x48281807,7,0x1000100000000000000000000⟩ :=
  fork (s:=⟨4,0x48281807,7,0x1000100000000000000000000⟩) (includeChild 80 n03953 (includeChild 96 n03954 (noneLeft _))) (by decide +kernel)
theorem n03956 : Solved ⟨5,0x6050281807,6,0x0⟩ :=
  fork (s:=⟨5,0x6050281807,6,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n03955 : Solved ⟨4,0x50281807,7,0x1000000000000000000000000⟩ :=
  fork (s:=⟨4,0x50281807,7,0x1000000000000000000000000⟩) (includeChild 96 n03956 (noneLeft _)) (by decide +kernel)
theorem n03957 : Solved ⟨4,0x60281807,7,0x0⟩ :=
  smaller 0x3120 0x6453210 3 (by decide +kernel)
theorem n03938 : Solved ⟨3,0x281807,8,0x1000101160001000000000000⟩ :=
  fork (s:=⟨3,0x281807,8,0x1000101160001000000000000⟩) (includeChild 48 n03939 (includeChild 65 n03949 (includeChild 66 n03950 (includeChild 68 n03951 (includeChild 72 n03952 (includeChild 80 n03955 (includeChild 96 n03957 (noneLeft _)))))))) (by decide +kernel)
theorem n03958 : Solved ⟨3,0x301807,8,0x1000101160000000000000000⟩ :=
  smaller 0x210 0x6534210 2 (by decide +kernel)
theorem n03959 : Solved ⟨3,0x411807,8,0x1000101140000000000000000⟩ :=
  smaller 0x210 0x5643210 2 (by decide +kernel)
theorem n03960 : Solved ⟨3,0x421807,8,0x1000101100000000000000000⟩ :=
  smaller 0x210 0x5643210 2 (by decide +kernel)
theorem n03961 : Solved ⟨3,0x441807,8,0x1000101000000000000000000⟩ :=
  smaller 0x210 0x5643210 2 (by decide +kernel)
theorem n03962 : Solved ⟨3,0x481807,8,0x1000100000000000000000000⟩ :=
  smaller 0x210 0x5643210 2 (by decide +kernel)
theorem n03963 : Solved ⟨3,0x501807,8,0x1000000000000000000000000⟩ :=
  smaller 0x210 0x5643210 2 (by decide +kernel)
theorem n03964 : Solved ⟨3,0x601807,8,0x0⟩ :=
  fork (s:=⟨3,0x601807,8,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n03934 : Solved ⟨2,0x1807,9,0x1000101160001011600000000⟩ :=
  fork (s:=⟨2,0x1807,9,0x1000101160001011600000000⟩) (includeChild 33 n03935 (includeChild 34 n03936 (includeChild 36 n03937 (includeChild 40 n03938 (includeChild 48 n03958 (includeChild 65 n03959 (includeChild 66 n03960 (includeChild 68 n03961 (includeChild 72 n03962 (includeChild 80 n03963 (includeChild 96 n03964 (noneLeft _)))))))))))) (by decide +kernel)
theorem n03973 : Solved ⟨10,0x2824222114120c0a1907,0,0x1000101160001000000000000⟩ :=
  identify 5 0xfedcba5468793210 0x6405213 (by decide +kernel)
theorem n03974 : Solved ⟨10,0x3024222114120c0a1907,0,0x1000101160000000000000000⟩ :=
  smaller 0x9876325410 0x6534210 9 (by decide +kernel)
theorem n03975 : Solved ⟨10,0x4124222114120c0a1907,0,0x1000101140000000000000000⟩ :=
  identify 12 0xfedcba9876543210 0x6543210 (by decide +kernel)
theorem n03976 : Solved ⟨10,0x4224222114120c0a1907,0,0x1000101100000000000000000⟩ :=
  overfull 1 (by decide +kernel)
theorem n03977 : Solved ⟨10,0x4424222114120c0a1907,0,0x1000101000000000000000000⟩ :=
  overfull 2 (by decide +kernel)
theorem n03978 : Solved ⟨10,0x4824222114120c0a1907,0,0x1000100000000000000000000⟩ :=
  identify 19 0xfedcba9687543210 0x6540213 (by decide +kernel)
theorem n03979 : Solved ⟨10,0x5024222114120c0a1907,0,0x1000000000000000000000000⟩ :=
  smaller 0x9876325410 0x6534210 9 (by decide +kernel)
theorem n03980 : Solved ⟨10,0x6024222114120c0a1907,0,0x0⟩ :=
  identify 44 0xfedcba9543268710 0x6430215 (by decide +kernel)
theorem n03972 : Solved ⟨9,0x24222114120c0a1907,1,0x1000101160001010000000000⟩ :=
  fork (s:=⟨9,0x24222114120c0a1907,1,0x1000101160001010000000000⟩) (includeChild 40 n03973 (includeChild 48 n03974 (includeChild 65 n03975 (includeChild 66 n03976 (includeChild 68 n03977 (includeChild 72 n03978 (includeChild 80 n03979 (includeChild 96 n03980 (noneLeft _))))))))) (by decide +kernel)
theorem n03982 : Solved ⟨10,0x3028222114120c0a1907,0,0x1000101160000000000000000⟩ :=
  smaller 0x7986534201 0x6521430 8 (by decide +kernel)
theorem n03983 : Solved ⟨10,0x4128222114120c0a1907,0,0x1000101140000000000000000⟩ :=
  identify 11 0xfedcab9876534201 0x6524310 (by decide +kernel)
theorem n03984 : Solved ⟨10,0x4228222114120c0a1907,0,0x1000101100000000000000000⟩ :=
  overfull 1 (by decide +kernel)
theorem n03985 : Solved ⟨10,0x4428222114120c0a1907,0,0x1000101000000000000000000⟩ :=
  identify 20 0xfedcba9678452310 0x6540132 (by decide +kernel)
theorem n03986 : Solved ⟨10,0x4828222114120c0a1907,0,0x1000100000000000000000000⟩ :=
  overfull 3 (by decide +kernel)
theorem n03987 : Solved ⟨10,0x5028222114120c0a1907,0,0x1000000000000000000000000⟩ :=
  smaller 0x9786534201 0x6521430 9 (by decide +kernel)
theorem n03988 : Solved ⟨10,0x6028222114120c0a1907,0,0x0⟩ :=
  identify 35 0xfedbca9534628701 0x6240315 (by decide +kernel)
theorem n03981 : Solved ⟨9,0x28222114120c0a1907,1,0x1000101160001000000000000⟩ :=
  fork (s:=⟨9,0x28222114120c0a1907,1,0x1000101160001000000000000⟩) (includeChild 48 n03982 (includeChild 65 n03983 (includeChild 66 n03984 (includeChild 68 n03985 (includeChild 72 n03986 (includeChild 80 n03987 (includeChild 96 n03988 (noneLeft _)))))))) (by decide +kernel)
theorem n03989 : Solved ⟨9,0x30222114120c0a1907,1,0x1000101160000000000000000⟩ :=
  smaller 0x876325410 0x6534210 8 (by decide +kernel)
theorem n03991 : Solved ⟨10,0x4241222114120c0a1907,0,0x1000101100000000000000000⟩ :=
  overfull 1 (by decide +kernel)
theorem n03992 : Solved ⟨10,0x4441222114120c0a1907,0,0x1000101000000000000000000⟩ :=
  identify 51 0xdcfeba7698543210 0x5643210 (by decide +kernel)
theorem n03993 : Solved ⟨10,0x4841222114120c0a1907,0,0x1000100000000000000000000⟩ :=
  identify 50 0xdcfeab7698534201 0x5624310 (by decide +kernel)
theorem n03994 : Solved ⟨10,0x5041222114120c0a1907,0,0x1000000000000000000000000⟩ :=
  smaller 0x9876325410 0x6534210 9 (by decide +kernel)
theorem n03995 : Solved ⟨10,0x6041222114120c0a1907,0,0x0⟩ :=
  identify 248 0xfeacbd9853427601 0x6243510 (by decide +kernel)
theorem n03990 : Solved ⟨9,0x41222114120c0a1907,1,0x1000101140000000000000000⟩ :=
  fork (s:=⟨9,0x41222114120c0a1907,1,0x1000101140000000000000000⟩) (includeChild 66 n03991 (includeChild 68 n03992 (includeChild 72 n03993 (includeChild 80 n03994 (includeChild 96 n03995 (noneLeft _)))))) (by decide +kernel)
theorem n03996 : Solved ⟨9,0x42222114120c0a1907,1,0x1000101100000000000000000⟩ :=
  overfull 1 (by decide +kernel)
theorem n03998 : Solved ⟨10,0x4844222114120c0a1907,0,0x1000100000000000000000000⟩ :=
  identify 77 0xfedcba8967452310 0x6540123 (by decide +kernel)
theorem n03999 : Solved ⟨10,0x5044222114120c0a1907,0,0x1000000000000000000000000⟩ :=
  smaller 0x9876325410 0x6534210 9 (by decide +kernel)
theorem n04000 : Solved ⟨10,0x6044222114120c0a1907,0,0x0⟩ :=
  identify 260 0xfecbad9845236710 0x6430512 (by decide +kernel)
theorem n03997 : Solved ⟨9,0x44222114120c0a1907,1,0x1000101000000000000000000⟩ :=
  fork (s:=⟨9,0x44222114120c0a1907,1,0x1000101000000000000000000⟩) (includeChild 72 n03998 (includeChild 80 n03999 (includeChild 96 n04000 (noneLeft _)))) (by decide +kernel)
theorem n04002 : Solved ⟨10,0x5048222114120c0a1907,0,0x1000000000000000000000000⟩ :=
  identify 79 0xfedcba9867534201 0x6520143 (by decide +kernel)
theorem n04003 : Solved ⟨10,0x6048222114120c0a1907,0,0x0⟩ :=
  identify 251 0xfecbad9854367210 0x6420513 (by decide +kernel)
theorem n04001 : Solved ⟨9,0x48222114120c0a1907,1,0x1000100000000000000000000⟩ :=
  fork (s:=⟨9,0x48222114120c0a1907,1,0x1000100000000000000000000⟩) (includeChild 80 n04002 (includeChild 96 n04003 (noneLeft _))) (by decide +kernel)
theorem n04004 : Solved ⟨9,0x50222114120c0a1907,1,0x1000000000000000000000000⟩ :=
  smaller 0x876325410 0x6534210 8 (by decide +kernel)
theorem n04005 : Solved ⟨9,0x60222114120c0a1907,1,0x0⟩ :=
  fork (s:=⟨9,0x60222114120c0a1907,1,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n03971 : Solved ⟨8,0x222114120c0a1907,2,0x1000101160001011000000000⟩ :=
  fork (s:=⟨8,0x222114120c0a1907,2,0x1000101160001011000000000⟩) (includeChild 36 n03972 (includeChild 40 n03981 (includeChild 48 n03989 (includeChild 65 n03990 (includeChild 66 n03996 (includeChild 68 n03997 (includeChild 72 n04001 (includeChild 80 n04004 (includeChild 96 n04005 (noneLeft _)))))))))) (by decide +kernel)
theorem n04006 : Solved ⟨8,0x242114120c0a1907,2,0x1000101160001010000000000⟩ :=
  smaller 0x76452310 0x6543120 7 (by decide +kernel)
theorem n04007 : Solved ⟨8,0x282114120c0a1907,2,0x1000101160001000000000000⟩ :=
  smaller 0x76534201 0x6521430 7 (by decide +kernel)
theorem n04008 : Solved ⟨8,0x302114120c0a1907,2,0x1000101160000000000000000⟩ :=
  smaller 0x76325410 0x6534210 7 (by decide +kernel)
theorem n04010 : Solved ⟨9,0x42412114120c0a1907,1,0x1000101100000000000000000⟩ :=
  smaller 0x687543210 0x5643210 7 (by decide +kernel)
theorem n04011 : Solved ⟨9,0x44412114120c0a1907,1,0x1000101000000000000000000⟩ :=
  smaller 0x687543210 0x5643210 7 (by decide +kernel)
theorem n04012 : Solved ⟨9,0x48412114120c0a1907,1,0x1000100000000000000000000⟩ :=
  smaller 0x687543210 0x5643210 7 (by decide +kernel)
theorem n04013 : Solved ⟨9,0x50412114120c0a1907,1,0x1000000000000000000000000⟩ :=
  smaller 0x687543210 0x5643210 7 (by decide +kernel)
theorem n04014 : Solved ⟨9,0x60412114120c0a1907,1,0x0⟩ :=
  fork (s:=⟨9,0x60412114120c0a1907,1,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n04009 : Solved ⟨8,0x412114120c0a1907,2,0x1000101140000000000000000⟩ :=
  fork (s:=⟨8,0x412114120c0a1907,2,0x1000101140000000000000000⟩) (includeChild 66 n04010 (includeChild 68 n04011 (includeChild 72 n04012 (includeChild 80 n04013 (includeChild 96 n04014 (noneLeft _)))))) (by decide +kernel)
theorem n04017 : Solved ⟨10,0x4844422114120c0a1907,0,0x1000100000000000000000000⟩ :=
  identify 535 0xedcfba6879543210 0x5640213 (by decide +kernel)
theorem n04018 : Solved ⟨10,0x5044422114120c0a1907,0,0x1000000000000000000000000⟩ :=
  smaller 0x9876325410 0x6534210 9 (by decide +kernel)
theorem n04019 : Solved ⟨10,0x6044422114120c0a1907,0,0x0⟩ :=
  identify 599 0xedcbfa9645237810 0x5436012 (by decide +kernel)
theorem n04016 : Solved ⟨9,0x44422114120c0a1907,1,0x1000101000000000000000000⟩ :=
  fork (s:=⟨9,0x44422114120c0a1907,1,0x1000101000000000000000000⟩) (includeChild 72 n04017 (includeChild 80 n04018 (includeChild 96 n04019 (noneLeft _)))) (by decide +kernel)
theorem n04021 : Solved ⟨10,0x5048422114120c0a1907,0,0x1000000000000000000000000⟩ :=
  smaller 0x7986534201 0x6521430 8 (by decide +kernel)
theorem n04022 : Solved ⟨10,0x6048422114120c0a1907,0,0x0⟩ :=
  identify 597 0xedcbfa9654378210 0x5426013 (by decide +kernel)
theorem n04020 : Solved ⟨9,0x48422114120c0a1907,1,0x1000100000000000000000000⟩ :=
  fork (s:=⟨9,0x48422114120c0a1907,1,0x1000100000000000000000000⟩) (includeChild 80 n04021 (includeChild 96 n04022 (noneLeft _))) (by decide +kernel)
theorem n04023 : Solved ⟨9,0x50422114120c0a1907,1,0x1000000000000000000000000⟩ :=
  smaller 0x876325410 0x6534210 8 (by decide +kernel)
theorem n04024 : Solved ⟨9,0x60422114120c0a1907,1,0x0⟩ :=
  fork (s:=⟨9,0x60422114120c0a1907,1,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n04015 : Solved ⟨8,0x422114120c0a1907,2,0x1000101100000000000000000⟩ :=
  fork (s:=⟨8,0x422114120c0a1907,2,0x1000101100000000000000000⟩) (includeChild 68 n04016 (includeChild 72 n04020 (includeChild 80 n04023 (includeChild 96 n04024 (noneLeft _))))) (by decide +kernel)
theorem n04025 : Solved ⟨8,0x442114120c0a1907,2,0x1000101000000000000000000⟩ :=
  smaller 0x76452310 0x6543120 7 (by decide +kernel)
theorem n04026 : Solved ⟨8,0x482114120c0a1907,2,0x1000100000000000000000000⟩ :=
  smaller 0x76534201 0x6521430 7 (by decide +kernel)
theorem n04027 : Solved ⟨8,0x502114120c0a1907,2,0x1000000000000000000000000⟩ :=
  smaller 0x76325410 0x6534210 7 (by decide +kernel)
theorem n04028 : Solved ⟨8,0x602114120c0a1907,2,0x0⟩ :=
  fork (s:=⟨8,0x602114120c0a1907,2,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n03970 : Solved ⟨7,0x2114120c0a1907,3,0x1000101160001011400000000⟩ :=
  fork (s:=⟨7,0x2114120c0a1907,3,0x1000101160001011400000000⟩) (includeChild 34 n03971 (includeChild 36 n04006 (includeChild 40 n04007 (includeChild 48 n04008 (includeChild 65 n04009 (includeChild 66 n04015 (includeChild 68 n04025 (includeChild 72 n04026 (includeChild 80 n04027 (includeChild 96 n04028 (noneLeft _))))))))))) (by decide +kernel)
theorem n04032 : Solved ⟨10,0x3028242214120c0a1907,0,0x1000101160000000000000000⟩ :=
  identify 4 0xfedcba8769325410 0x6053214 (by decide +kernel)
theorem n04033 : Solved ⟨10,0x4128242214120c0a1907,0,0x1000101140000000000000000⟩ :=
  smaller 0x8769543210 0x5643210 6 (by decide +kernel)
theorem n04034 : Solved ⟨10,0x4228242214120c0a1907,0,0x1000101100000000000000000⟩ :=
  overfull 1 (by decide +kernel)
theorem n04035 : Solved ⟨10,0x4428242214120c0a1907,0,0x1000101000000000000000000⟩ :=
  overfull 2 (by decide +kernel)
theorem n04036 : Solved ⟨10,0x4828242214120c0a1907,0,0x1000100000000000000000000⟩ :=
  overfull 3 (by decide +kernel)
theorem n04037 : Solved ⟨10,0x5028242214120c0a1907,0,0x1000000000000000000000000⟩ :=
  identify 28 0xfedbac9876325410 0x6053214 (by decide +kernel)
theorem n04038 : Solved ⟨10,0x6028242214120c0a1907,0,0x0⟩ :=
  identify 41 0xfedbac9543726810 0x6042135 (by decide +kernel)
theorem n04031 : Solved ⟨9,0x28242214120c0a1907,1,0x1000101160001000000000000⟩ :=
  fork (s:=⟨9,0x28242214120c0a1907,1,0x1000101160001000000000000⟩) (includeChild 48 n04032 (includeChild 65 n04033 (includeChild 66 n04034 (includeChild 68 n04035 (includeChild 72 n04036 (includeChild 80 n04037 (includeChild 96 n04038 (noneLeft _)))))))) (by decide +kernel)
theorem n04039 : Solved ⟨9,0x30242214120c0a1907,1,0x1000101160000000000000000⟩ :=
  smaller 0x876325410 0x6534210 8 (by decide +kernel)
theorem n04040 : Solved ⟨9,0x41242214120c0a1907,1,0x1000101140000000000000000⟩ :=
  smaller 0x768543210 0x5643210 6 (by decide +kernel)
theorem n04041 : Solved ⟨9,0x42242214120c0a1907,1,0x1000101100000000000000000⟩ :=
  overfull 1 (by decide +kernel)
theorem n04042 : Solved ⟨9,0x44242214120c0a1907,1,0x1000101000000000000000000⟩ :=
  overfull 2 (by decide +kernel)
theorem n04044 : Solved ⟨10,0x5048242214120c0a1907,0,0x1000000000000000000000000⟩ :=
  identify 80 0xdcfeba6789234510 0x5603412 (by decide +kernel)
theorem n04045 : Solved ⟨10,0x6048242214120c0a1907,0,0x0⟩ :=
  identify 566 0xfebacd9854763210 0x6045213 (by decide +kernel)
theorem n04043 : Solved ⟨9,0x48242214120c0a1907,1,0x1000100000000000000000000⟩ :=
  fork (s:=⟨9,0x48242214120c0a1907,1,0x1000100000000000000000000⟩) (includeChild 80 n04044 (includeChild 96 n04045 (noneLeft _))) (by decide +kernel)
theorem n04046 : Solved ⟨9,0x50242214120c0a1907,1,0x1000000000000000000000000⟩ :=
  smaller 0x876325410 0x6534210 8 (by decide +kernel)
theorem n04047 : Solved ⟨9,0x60242214120c0a1907,1,0x0⟩ :=
  fork (s:=⟨9,0x60242214120c0a1907,1,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n04030 : Solved ⟨8,0x242214120c0a1907,2,0x1000101160001010000000000⟩ :=
  fork (s:=⟨8,0x242214120c0a1907,2,0x1000101160001010000000000⟩) (includeChild 40 n04031 (includeChild 48 n04039 (includeChild 65 n04040 (includeChild 66 n04041 (includeChild 68 n04042 (includeChild 72 n04043 (includeChild 80 n04046 (includeChild 96 n04047 (noneLeft _))))))))) (by decide +kernel)
theorem n04049 : Solved ⟨9,0x30282214120c0a1907,1,0x1000101160000000000000000⟩ :=
  smaller 0x687534201 0x6521430 7 (by decide +kernel)
theorem n04050 : Solved ⟨9,0x41282214120c0a1907,1,0x1000101140000000000000000⟩ :=
  smaller 0x768543210 0x5643210 6 (by decide +kernel)
theorem n04051 : Solved ⟨9,0x42282214120c0a1907,1,0x1000101100000000000000000⟩ :=
  overfull 1 (by decide +kernel)
theorem n04053 : Solved ⟨10,0x4844282214120c0a1907,0,0x1000100000000000000000000⟩ :=
  overfull 3 (by decide +kernel)
theorem n04054 : Solved ⟨10,0x5044282214120c0a1907,0,0x1000000000000000000000000⟩ :=
  identify 78 0xdcfeba6798543210 0x5604213 (by decide +kernel)
theorem n04055 : Solved ⟨10,0x6044282214120c0a1907,0,0x0⟩ :=
  identify 573 0xfebacd9845672310 0x6045132 (by decide +kernel)
theorem n04052 : Solved ⟨9,0x44282214120c0a1907,1,0x1000101000000000000000000⟩ :=
  fork (s:=⟨9,0x44282214120c0a1907,1,0x1000101000000000000000000⟩) (includeChild 72 n04053 (includeChild 80 n04054 (includeChild 96 n04055 (noneLeft _)))) (by decide +kernel)
theorem n04056 : Solved ⟨9,0x48282214120c0a1907,1,0x1000100000000000000000000⟩ :=
  overfull 3 (by decide +kernel)
theorem n04057 : Solved ⟨9,0x50282214120c0a1907,1,0x1000000000000000000000000⟩ :=
  smaller 0x867534201 0x6521430 8 (by decide +kernel)
theorem n04058 : Solved ⟨9,0x60282214120c0a1907,1,0x0⟩ :=
  fork (s:=⟨9,0x60282214120c0a1907,1,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n04048 : Solved ⟨8,0x282214120c0a1907,2,0x1000101160001000000000000⟩ :=
  fork (s:=⟨8,0x282214120c0a1907,2,0x1000101160001000000000000⟩) (includeChild 48 n04049 (includeChild 65 n04050 (includeChild 66 n04051 (includeChild 68 n04052 (includeChild 72 n04056 (includeChild 80 n04057 (includeChild 96 n04058 (noneLeft _)))))))) (by decide +kernel)
theorem n04059 : Solved ⟨8,0x302214120c0a1907,2,0x1000101160000000000000000⟩ :=
  smaller 0x76325410 0x6534210 7 (by decide +kernel)
theorem n04060 : Solved ⟨8,0x412214120c0a1907,2,0x1000101140000000000000000⟩ :=
  smaller 0x67543210 0x5643210 6 (by decide +kernel)
theorem n04061 : Solved ⟨8,0x422214120c0a1907,2,0x1000101100000000000000000⟩ :=
  overfull 1 (by decide +kernel)
theorem n04063 : Solved ⟨9,0x48442214120c0a1907,1,0x1000100000000000000000000⟩ :=
  smaller 0x687452310 0x5643120 7 (by decide +kernel)
theorem n04064 : Solved ⟨9,0x50442214120c0a1907,1,0x1000000000000000000000000⟩ :=
  smaller 0x876325410 0x6534210 8 (by decide +kernel)
theorem n04065 : Solved ⟨9,0x60442214120c0a1907,1,0x0⟩ :=
  fork (s:=⟨9,0x60442214120c0a1907,1,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n04062 : Solved ⟨8,0x442214120c0a1907,2,0x1000101000000000000000000⟩ :=
  fork (s:=⟨8,0x442214120c0a1907,2,0x1000101000000000000000000⟩) (includeChild 72 n04063 (includeChild 80 n04064 (includeChild 96 n04065 (noneLeft _)))) (by decide +kernel)
theorem n04067 : Solved ⟨9,0x50482214120c0a1907,1,0x1000000000000000000000000⟩ :=
  smaller 0x687534201 0x5621430 7 (by decide +kernel)
theorem n04068 : Solved ⟨9,0x60482214120c0a1907,1,0x0⟩ :=
  fork (s:=⟨9,0x60482214120c0a1907,1,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n04066 : Solved ⟨8,0x482214120c0a1907,2,0x1000100000000000000000000⟩ :=
  fork (s:=⟨8,0x482214120c0a1907,2,0x1000100000000000000000000⟩) (includeChild 80 n04067 (includeChild 96 n04068 (noneLeft _))) (by decide +kernel)
theorem n04069 : Solved ⟨8,0x502214120c0a1907,2,0x1000000000000000000000000⟩ :=
  smaller 0x76325410 0x6534210 7 (by decide +kernel)
theorem n04070 : Solved ⟨8,0x602214120c0a1907,2,0x0⟩ :=
  fork (s:=⟨8,0x602214120c0a1907,2,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n04029 : Solved ⟨7,0x2214120c0a1907,3,0x1000101160001011000000000⟩ :=
  fork (s:=⟨7,0x2214120c0a1907,3,0x1000101160001011000000000⟩) (includeChild 36 n04030 (includeChild 40 n04048 (includeChild 48 n04059 (includeChild 65 n04060 (includeChild 66 n04061 (includeChild 68 n04062 (includeChild 72 n04066 (includeChild 80 n04069 (includeChild 96 n04070 (noneLeft _)))))))))) (by decide +kernel)
theorem n04071 : Solved ⟨7,0x2414120c0a1907,3,0x1000101160001010000000000⟩ :=
  smaller 0x6452310 0x6543120 6 (by decide +kernel)
theorem n04072 : Solved ⟨7,0x2814120c0a1907,3,0x1000101160001000000000000⟩ :=
  smaller 0x6534201 0x6521430 6 (by decide +kernel)
theorem n04073 : Solved ⟨7,0x3014120c0a1907,3,0x1000101160000000000000000⟩ :=
  smaller 0x6325410 0x6534210 6 (by decide +kernel)
theorem n04074 : Solved ⟨7,0x4114120c0a1907,3,0x1000101140000000000000000⟩ :=
  smaller 0x6543210 0x5643210 6 (by decide +kernel)
theorem n04075 : Solved ⟨7,0x4214120c0a1907,3,0x1000101100000000000000000⟩ :=
  smaller 0x6543210 0x5643210 6 (by decide +kernel)
theorem n04076 : Solved ⟨7,0x4414120c0a1907,3,0x1000101000000000000000000⟩ :=
  smaller 0x6543210 0x5643210 6 (by decide +kernel)
theorem n04077 : Solved ⟨7,0x4814120c0a1907,3,0x1000100000000000000000000⟩ :=
  smaller 0x6543210 0x5643210 6 (by decide +kernel)
theorem n04078 : Solved ⟨7,0x5014120c0a1907,3,0x1000000000000000000000000⟩ :=
  smaller 0x6543210 0x5643210 6 (by decide +kernel)
theorem n04079 : Solved ⟨7,0x6014120c0a1907,3,0x0⟩ :=
  fork (s:=⟨7,0x6014120c0a1907,3,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n03969 : Solved ⟨6,0x14120c0a1907,4,0x1000101160001011600000000⟩ :=
  fork (s:=⟨6,0x14120c0a1907,4,0x1000101160001011600000000⟩) (includeChild 33 n03970 (includeChild 34 n04029 (includeChild 36 n04071 (includeChild 40 n04072 (includeChild 48 n04073 (includeChild 65 n04074 (includeChild 66 n04075 (includeChild 68 n04076 (includeChild 72 n04077 (includeChild 80 n04078 (includeChild 96 n04079 (noneLeft _)))))))))))) (by decide +kernel)
theorem n04084 : Solved ⟨10,0x3028242221120c0a1907,0,0x1000101160000000000000000⟩ :=
  overfull 5 (by decide +kernel)
theorem n04085 : Solved ⟨10,0x4128242221120c0a1907,0,0x1000101140000000000000000⟩ :=
  identify 14 0xfedcba9473685210 0x6425130 (by decide +kernel)
theorem n04086 : Solved ⟨10,0x4228242221120c0a1907,0,0x1000101100000000000000000⟩ :=
  overfull 1 (by decide +kernel)
theorem n04087 : Solved ⟨10,0x4428242221120c0a1907,0,0x1000101000000000000000000⟩ :=
  identify 37 0xfedcba9456872310 0x6405132 (by decide +kernel)
theorem n04088 : Solved ⟨10,0x4828242221120c0a1907,0,0x1000100000000000000000000⟩ :=
  overfull 3 (by decide +kernel)
theorem n04089 : Solved ⟨10,0x5028242221120c0a1907,0,0x1000000000000000000000000⟩ :=
  identify 538 0xfedbac9735486201 0x6204531 (by decide +kernel)
theorem n04090 : Solved ⟨10,0x6028242221120c0a1907,0,0x0⟩ :=
  overfull 5 (by decide +kernel)
theorem n04083 : Solved ⟨9,0x28242221120c0a1907,1,0x1000101160001000000000000⟩ :=
  fork (s:=⟨9,0x28242221120c0a1907,1,0x1000101160001000000000000⟩) (includeChild 48 n04084 (includeChild 65 n04085 (includeChild 66 n04086 (includeChild 68 n04087 (includeChild 72 n04088 (includeChild 80 n04089 (includeChild 96 n04090 (noneLeft _)))))))) (by decide +kernel)
theorem n04092 : Solved ⟨10,0x4130242221120c0a1907,0,0x1000101140000000000000000⟩ :=
  identify 21 0xfedacb9378426501 0x6243510 (by decide +kernel)
theorem n04093 : Solved ⟨10,0x4230242221120c0a1907,0,0x1000101100000000000000000⟩ :=
  overfull 1 (by decide +kernel)
theorem n04094 : Solved ⟨10,0x4430242221120c0a1907,0,0x1000101000000000000000000⟩ :=
  identify 43 0xfedbca9238456710 0x6340512 (by decide +kernel)
theorem n04095 : Solved ⟨10,0x4830242221120c0a1907,0,0x1000100000000000000000000⟩ :=
  identify 27 0xfedcba9847356210 0x6420513 (by decide +kernel)
theorem n04096 : Solved ⟨10,0x5030242221120c0a1907,0,0x1000000000000000000000000⟩ :=
  identify 32 0xfedcba9327568410 0x6320514 (by decide +kernel)
theorem n04097 : Solved ⟨10,0x6030242221120c0a1907,0,0x0⟩ :=
  overfull 5 (by decide +kernel)
theorem n04091 : Solved ⟨9,0x30242221120c0a1907,1,0x1000101160000000000000000⟩ :=
  fork (s:=⟨9,0x30242221120c0a1907,1,0x1000101160000000000000000⟩) (includeChild 65 n04092 (includeChild 66 n04093 (includeChild 68 n04094 (includeChild 72 n04095 (includeChild 80 n04096 (includeChild 96 n04097 (noneLeft _))))))) (by decide +kernel)
theorem n04099 : Solved ⟨10,0x4241242221120c0a1907,0,0x1000101100000000000000000⟩ :=
  overfull 1 (by decide +kernel)
theorem n04100 : Solved ⟨10,0x4441242221120c0a1907,0,0x1000101000000000000000000⟩ :=
  identify 115 0xfecbda9846752310 0x6453120 (by decide +kernel)
theorem n04101 : Solved ⟨10,0x4841242221120c0a1907,0,0x1000100000000000000000000⟩ :=
  identify 60 0xfecbda9847653210 0x6452130 (by decide +kernel)
theorem n04102 : Solved ⟨10,0x5041242221120c0a1907,0,0x1000000000000000000000000⟩ :=
  identify 228 0xfedbac9876532410 0x6532410 (by decide +kernel)
theorem n04103 : Solved ⟨10,0x6041242221120c0a1907,0,0x0⟩ :=
  identify 118 0xfedcab9843726510 0x6423150 (by decide +kernel)
theorem n04098 : Solved ⟨9,0x41242221120c0a1907,1,0x1000101140000000000000000⟩ :=
  fork (s:=⟨9,0x41242221120c0a1907,1,0x1000101140000000000000000⟩) (includeChild 66 n04099 (includeChild 68 n04100 (includeChild 72 n04101 (includeChild 80 n04102 (includeChild 96 n04103 (noneLeft _)))))) (by decide +kernel)
theorem n04104 : Solved ⟨9,0x42242221120c0a1907,1,0x1000101100000000000000000⟩ :=
  overfull 1 (by decide +kernel)
theorem n04106 : Solved ⟨10,0x4844242221120c0a1907,0,0x1000100000000000000000000⟩ :=
  identify 116 0xfecbda8945672310 0x6450123 (by decide +kernel)
theorem n04107 : Solved ⟨10,0x5044242221120c0a1907,0,0x1000000000000000000000000⟩ :=
  identify 233 0xfedbac9856723410 0x6530412 (by decide +kernel)
theorem n04108 : Solved ⟨10,0x6044242221120c0a1907,0,0x0⟩ :=
  identify 184 0xfedcba9842356710 0x6430152 (by decide +kernel)
theorem n04105 : Solved ⟨9,0x44242221120c0a1907,1,0x1000101000000000000000000⟩ :=
  fork (s:=⟨9,0x44242221120c0a1907,1,0x1000101000000000000000000⟩) (includeChild 72 n04106 (includeChild 80 n04107 (includeChild 96 n04108 (noneLeft _)))) (by decide +kernel)
theorem n04110 : Solved ⟨10,0x5048242221120c0a1907,0,0x1000000000000000000000000⟩ :=
  identify 247 0xfedbac9875634201 0x6520413 (by decide +kernel)
theorem n04111 : Solved ⟨10,0x6048242221120c0a1907,0,0x0⟩ :=
  identify 121 0xfedcba9847356210 0x6420153 (by decide +kernel)
theorem n04109 : Solved ⟨9,0x48242221120c0a1907,1,0x1000100000000000000000000⟩ :=
  fork (s:=⟨9,0x48242221120c0a1907,1,0x1000100000000000000000000⟩) (includeChild 80 n04110 (includeChild 96 n04111 (noneLeft _))) (by decide +kernel)
theorem n04113 : Solved ⟨10,0x6050242221120c0a1907,0,0x0⟩ :=
  identify 254 0xfebcad8937254601 0x6230415 (by decide +kernel)
theorem n04112 : Solved ⟨9,0x50242221120c0a1907,1,0x1000000000000000000000000⟩ :=
  fork (s:=⟨9,0x50242221120c0a1907,1,0x1000000000000000000000000⟩) (includeChild 96 n04113 (noneLeft _)) (by decide +kernel)
theorem n04114 : Solved ⟨9,0x60242221120c0a1907,1,0x0⟩ :=
  fork (s:=⟨9,0x60242221120c0a1907,1,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n04082 : Solved ⟨8,0x242221120c0a1907,2,0x1000101160001010000000000⟩ :=
  fork (s:=⟨8,0x242221120c0a1907,2,0x1000101160001010000000000⟩) (includeChild 40 n04083 (includeChild 48 n04091 (includeChild 65 n04098 (includeChild 66 n04104 (includeChild 68 n04105 (includeChild 72 n04109 (includeChild 80 n04112 (includeChild 96 n04114 (noneLeft _))))))))) (by decide +kernel)
theorem n04116 : Solved ⟨9,0x30282221120c0a1907,1,0x1000101160000000000000000⟩ :=
  smaller 0x687534201 0x6521430 7 (by decide +kernel)
theorem n04118 : Solved ⟨10,0x4241282221120c0a1907,0,0x1000101100000000000000000⟩ :=
  overfull 1 (by decide +kernel)
theorem n04119 : Solved ⟨10,0x4441282221120c0a1907,0,0x1000101000000000000000000⟩ :=
  identify 341 0xcbfeda4986753210 0x4652130 (by decide +kernel)
theorem n04120 : Solved ⟨10,0x4841282221120c0a1907,0,0x1000100000000000000000000⟩ :=
  overfull 3 (by decide +kernel)
theorem n04121 : Solved ⟨10,0x5041282221120c0a1907,0,0x1000000000000000000000000⟩ :=
  smaller 0x9867534201 0x6521430 9 (by decide +kernel)
theorem n04122 : Solved ⟨10,0x6041282221120c0a1907,0,0x0⟩ :=
  identify 101 0xfebadc9834276501 0x6243150 (by decide +kernel)
theorem n04117 : Solved ⟨9,0x41282221120c0a1907,1,0x1000101140000000000000000⟩ :=
  fork (s:=⟨9,0x41282221120c0a1907,1,0x1000101140000000000000000⟩) (includeChild 66 n04118 (includeChild 68 n04119 (includeChild 72 n04120 (includeChild 80 n04121 (includeChild 96 n04122 (noneLeft _)))))) (by decide +kernel)
theorem n04123 : Solved ⟨9,0x42282221120c0a1907,1,0x1000101100000000000000000⟩ :=
  overfull 1 (by decide +kernel)
theorem n04125 : Solved ⟨10,0x4844282221120c0a1907,0,0x1000100000000000000000000⟩ :=
  overfull 3 (by decide +kernel)
theorem n04126 : Solved ⟨10,0x5044282221120c0a1907,0,0x1000000000000000000000000⟩ :=
  identify 596 0xfedacb9856743210 0x6504213 (by decide +kernel)
theorem n04127 : Solved ⟨10,0x6044282221120c0a1907,0,0x0⟩ :=
  identify 570 0xfedcab8945326710 0x6402135 (by decide +kernel)
theorem n04124 : Solved ⟨9,0x44282221120c0a1907,1,0x1000101000000000000000000⟩ :=
  fork (s:=⟨9,0x44282221120c0a1907,1,0x1000101000000000000000000⟩) (includeChild 72 n04125 (includeChild 80 n04126 (includeChild 96 n04127 (noneLeft _)))) (by decide +kernel)
theorem n04128 : Solved ⟨9,0x48282221120c0a1907,1,0x1000100000000000000000000⟩ :=
  overfull 3 (by decide +kernel)
theorem n04129 : Solved ⟨9,0x50282221120c0a1907,1,0x1000000000000000000000000⟩ :=
  smaller 0x867534201 0x6521430 8 (by decide +kernel)
theorem n04130 : Solved ⟨9,0x60282221120c0a1907,1,0x0⟩ :=
  fork (s:=⟨9,0x60282221120c0a1907,1,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n04115 : Solved ⟨8,0x282221120c0a1907,2,0x1000101160001000000000000⟩ :=
  fork (s:=⟨8,0x282221120c0a1907,2,0x1000101160001000000000000⟩) (includeChild 48 n04116 (includeChild 65 n04117 (includeChild 66 n04123 (includeChild 68 n04124 (includeChild 72 n04128 (includeChild 80 n04129 (includeChild 96 n04130 (noneLeft _)))))))) (by decide +kernel)
theorem n04133 : Solved ⟨10,0x4241302221120c0a1907,0,0x1000101100000000000000000⟩ :=
  overfull 1 (by decide +kernel)
theorem n04134 : Solved ⟨10,0x4441302221120c0a1907,0,0x1000101000000000000000000⟩ :=
  identify 230 0xfedbca9876532410 0x6534210 (by decide +kernel)
theorem n04135 : Solved ⟨10,0x4841302221120c0a1907,0,0x1000100000000000000000000⟩ :=
  identify 66 0xfebadc9837654201 0x6254130 (by decide +kernel)
theorem n04136 : Solved ⟨10,0x5041302221120c0a1907,0,0x1000000000000000000000000⟩ :=
  identify 98 0xfebadc9836752401 0x6253140 (by decide +kernel)
theorem n04137 : Solved ⟨10,0x6041302221120c0a1907,0,0x0⟩ :=
  identify 102 0xfebadc9834726501 0x6243150 (by decide +kernel)
theorem n04132 : Solved ⟨9,0x41302221120c0a1907,1,0x1000101140000000000000000⟩ :=
  fork (s:=⟨9,0x41302221120c0a1907,1,0x1000101140000000000000000⟩) (includeChild 66 n04133 (includeChild 68 n04134 (includeChild 72 n04135 (includeChild 80 n04136 (includeChild 96 n04137 (noneLeft _)))))) (by decide +kernel)
theorem n04138 : Solved ⟨9,0x42302221120c0a1907,1,0x1000101100000000000000000⟩ :=
  overfull 1 (by decide +kernel)
theorem n04140 : Solved ⟨10,0x4844302221120c0a1907,0,0x1000100000000000000000000⟩ :=
  identify 246 0xfedcab8975643210 0x6540213 (by decide +kernel)
theorem n04141 : Solved ⟨10,0x5044302221120c0a1907,0,0x1000000000000000000000000⟩ :=
  identify 231 0xfedcab8956732410 0x6530214 (by decide +kernel)
theorem n04142 : Solved ⟨10,0x6044302221120c0a1907,0,0x0⟩ :=
  identify 263 0xfedcab8947325610 0x6430215 (by decide +kernel)
theorem n04139 : Solved ⟨9,0x44302221120c0a1907,1,0x1000101000000000000000000⟩ :=
  fork (s:=⟨9,0x44302221120c0a1907,1,0x1000101000000000000000000⟩) (includeChild 72 n04140 (includeChild 80 n04141 (includeChild 96 n04142 (noneLeft _)))) (by decide +kernel)
theorem n04144 : Solved ⟨10,0x5048302221120c0a1907,0,0x1000000000000000000000000⟩ :=
  identify 132 0xfecbda9835674201 0x6250143 (by decide +kernel)
theorem n04145 : Solved ⟨10,0x6048302221120c0a1907,0,0x0⟩ :=
  identify 135 0xfecbda9834756201 0x6240153 (by decide +kernel)
theorem n04143 : Solved ⟨9,0x48302221120c0a1907,1,0x1000100000000000000000000⟩ :=
  fork (s:=⟨9,0x48302221120c0a1907,1,0x1000100000000000000000000⟩) (includeChild 80 n04144 (includeChild 96 n04145 (noneLeft _))) (by decide +kernel)
theorem n04147 : Solved ⟨10,0x6050302221120c0a1907,0,0x0⟩ :=
  identify 159 0xfecbda9832564701 0x6230154 (by decide +kernel)
theorem n04146 : Solved ⟨9,0x50302221120c0a1907,1,0x1000000000000000000000000⟩ :=
  fork (s:=⟨9,0x50302221120c0a1907,1,0x1000000000000000000000000⟩) (includeChild 96 n04147 (noneLeft _)) (by decide +kernel)
theorem n04148 : Solved ⟨9,0x60302221120c0a1907,1,0x0⟩ :=
  fork (s:=⟨9,0x60302221120c0a1907,1,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n04131 : Solved ⟨8,0x302221120c0a1907,2,0x1000101160000000000000000⟩ :=
  fork (s:=⟨8,0x302221120c0a1907,2,0x1000101160000000000000000⟩) (includeChild 65 n04132 (includeChild 66 n04138 (includeChild 68 n04139 (includeChild 72 n04143 (includeChild 80 n04146 (includeChild 96 n04148 (noneLeft _))))))) (by decide +kernel)
theorem n04150 : Solved ⟨9,0x42412221120c0a1907,1,0x1000101100000000000000000⟩ :=
  overfull 1 (by decide +kernel)
theorem n04152 : Solved ⟨10,0x4844412221120c0a1907,0,0x1000100000000000000000000⟩ :=
  smaller 0x6589734201 0x5621430 7 (by decide +kernel)
theorem n04153 : Solved ⟨10,0x5044412221120c0a1907,0,0x1000000000000000000000000⟩ :=
  identify 87 0xedfbac6589732410 0x5632410 (by decide +kernel)
theorem n04154 : Solved ⟨10,0x6044412221120c0a1907,0,0x0⟩ :=
  identify 436 0xdceafb4965837210 0x4526310 (by decide +kernel)
theorem n04151 : Solved ⟨9,0x44412221120c0a1907,1,0x1000101000000000000000000⟩ :=
  fork (s:=⟨9,0x44412221120c0a1907,1,0x1000101000000000000000000⟩) (includeChild 72 n04152 (includeChild 80 n04153 (includeChild 96 n04154 (noneLeft _)))) (by decide +kernel)
theorem n04156 : Solved ⟨10,0x5048412221120c0a1907,0,0x1000000000000000000000000⟩ :=
  smaller 0x6598734201 0x5621430 7 (by decide +kernel)
theorem n04157 : Solved ⟨10,0x6048412221120c0a1907,0,0x0⟩ :=
  identify 337 0xbadcef3496587201 0x2456310 (by decide +kernel)
theorem n04155 : Solved ⟨9,0x48412221120c0a1907,1,0x1000100000000000000000000⟩ :=
  fork (s:=⟨9,0x48412221120c0a1907,1,0x1000100000000000000000000⟩) (includeChild 80 n04156 (includeChild 96 n04157 (noneLeft _))) (by decide +kernel)
theorem n04159 : Solved ⟨10,0x6050412221120c0a1907,0,0x0⟩ :=
  identify 347 0xbaedfc3965847201 0x2546310 (by decide +kernel)
theorem n04158 : Solved ⟨9,0x50412221120c0a1907,1,0x1000000000000000000000000⟩ :=
  fork (s:=⟨9,0x50412221120c0a1907,1,0x1000000000000000000000000⟩) (includeChild 96 n04159 (noneLeft _)) (by decide +kernel)
theorem n04160 : Solved ⟨9,0x60412221120c0a1907,1,0x0⟩ :=
  fork (s:=⟨9,0x60412221120c0a1907,1,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n04149 : Solved ⟨8,0x412221120c0a1907,2,0x1000101140000000000000000⟩ :=
  fork (s:=⟨8,0x412221120c0a1907,2,0x1000101140000000000000000⟩) (includeChild 66 n04150 (includeChild 68 n04151 (includeChild 72 n04155 (includeChild 80 n04158 (includeChild 96 n04160 (noneLeft _)))))) (by decide +kernel)
theorem n04161 : Solved ⟨8,0x422221120c0a1907,2,0x1000101100000000000000000⟩ :=
  overfull 1 (by decide +kernel)
theorem n04164 : Solved ⟨10,0x5048442221120c0a1907,0,0x1000000000000000000000000⟩ :=
  identify 234 0xedbcfa5673948201 0x5246031 (by decide +kernel)
theorem n04165 : Solved ⟨10,0x6048442221120c0a1907,0,0x0⟩ :=
  identify 445 0xdcebfa4956738210 0x4526013 (by decide +kernel)
theorem n04163 : Solved ⟨9,0x48442221120c0a1907,1,0x1000100000000000000000000⟩ :=
  fork (s:=⟨9,0x48442221120c0a1907,1,0x1000100000000000000000000⟩) (includeChild 80 n04164 (includeChild 96 n04165 (noneLeft _))) (by decide +kernel)
theorem n04167 : Solved ⟨10,0x6050442221120c0a1907,0,0x0⟩ :=
  identify 294 0xebdcfa9563784201 0x5243601 (by decide +kernel)
theorem n04166 : Solved ⟨9,0x50442221120c0a1907,1,0x1000000000000000000000000⟩ :=
  fork (s:=⟨9,0x50442221120c0a1907,1,0x1000000000000000000000000⟩) (includeChild 96 n04167 (noneLeft _)) (by decide +kernel)
theorem n04168 : Solved ⟨9,0x60442221120c0a1907,1,0x0⟩ :=
  fork (s:=⟨9,0x60442221120c0a1907,1,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n04162 : Solved ⟨8,0x442221120c0a1907,2,0x1000101000000000000000000⟩ :=
  fork (s:=⟨8,0x442221120c0a1907,2,0x1000101000000000000000000⟩) (includeChild 72 n04163 (includeChild 80 n04166 (includeChild 96 n04168 (noneLeft _)))) (by decide +kernel)
theorem n04171 : Solved ⟨10,0x6050482221120c0a1907,0,0x0⟩ :=
  identify 442 0xcbedfa3956847201 0x2546031 (by decide +kernel)
theorem n04170 : Solved ⟨9,0x50482221120c0a1907,1,0x1000000000000000000000000⟩ :=
  fork (s:=⟨9,0x50482221120c0a1907,1,0x1000000000000000000000000⟩) (includeChild 96 n04171 (noneLeft _)) (by decide +kernel)
theorem n04172 : Solved ⟨9,0x60482221120c0a1907,1,0x0⟩ :=
  fork (s:=⟨9,0x60482221120c0a1907,1,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n04169 : Solved ⟨8,0x482221120c0a1907,2,0x1000100000000000000000000⟩ :=
  fork (s:=⟨8,0x482221120c0a1907,2,0x1000100000000000000000000⟩) (includeChild 80 n04170 (includeChild 96 n04172 (noneLeft _))) (by decide +kernel)
theorem n04174 : Solved ⟨9,0x60502221120c0a1907,1,0x0⟩ :=
  fork (s:=⟨9,0x60502221120c0a1907,1,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n04173 : Solved ⟨8,0x502221120c0a1907,2,0x1000000000000000000000000⟩ :=
  fork (s:=⟨8,0x502221120c0a1907,2,0x1000000000000000000000000⟩) (includeChild 96 n04174 (noneLeft _)) (by decide +kernel)
theorem n04175 : Solved ⟨8,0x602221120c0a1907,2,0x0⟩ :=
  fork (s:=⟨8,0x602221120c0a1907,2,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n04081 : Solved ⟨7,0x2221120c0a1907,3,0x1000101160001011000000000⟩ :=
  fork (s:=⟨7,0x2221120c0a1907,3,0x1000101160001011000000000⟩) (includeChild 36 n04082 (includeChild 40 n04115 (includeChild 48 n04131 (includeChild 65 n04149 (includeChild 66 n04161 (includeChild 68 n04162 (includeChild 72 n04169 (includeChild 80 n04173 (includeChild 96 n04175 (noneLeft _)))))))))) (by decide +kernel)
theorem n04177 : Solved ⟨8,0x282421120c0a1907,2,0x1000101160001000000000000⟩ :=
  smaller 0x67534201 0x6521430 6 (by decide +kernel)
theorem n04180 : Solved ⟨10,0x4241302421120c0a1907,0,0x1000101100000000000000000⟩ :=
  smaller 0x7659843210 0x5643210 6 (by decide +kernel)
theorem n04181 : Solved ⟨10,0x4441302421120c0a1907,0,0x1000101000000000000000000⟩ :=
  identify 56 0xfedabc9876524301 0x6513420 (by decide +kernel)
theorem n04182 : Solved ⟨10,0x4841302421120c0a1907,0,0x1000100000000000000000000⟩ :=
  smaller 0x9867534201 0x6521430 9 (by decide +kernel)
theorem n04183 : Solved ⟨10,0x5041302421120c0a1907,0,0x1000000000000000000000000⟩ :=
  smaller 0x9867534201 0x6521430 9 (by decide +kernel)
theorem n04184 : Solved ⟨10,0x6041302421120c0a1907,0,0x0⟩ :=
  identify 108 0xfebdca9836472501 0x6243150 (by decide +kernel)
theorem n04179 : Solved ⟨9,0x41302421120c0a1907,1,0x1000101140000000000000000⟩ :=
  fork (s:=⟨9,0x41302421120c0a1907,1,0x1000101140000000000000000⟩) (includeChild 66 n04180 (includeChild 68 n04181 (includeChild 72 n04182 (includeChild 80 n04183 (includeChild 96 n04184 (noneLeft _)))))) (by decide +kernel)
theorem n04186 : Solved ⟨10,0x4442302421120c0a1907,0,0x1000101000000000000000000⟩ :=
  identify 94 0xfedbca8975623410 0x6534012 (by decide +kernel)
theorem n04187 : Solved ⟨10,0x4842302421120c0a1907,0,0x1000100000000000000000000⟩ :=
  identify 107 0xfecbda8974635210 0x6425013 (by decide +kernel)
theorem n04188 : Solved ⟨10,0x5042302421120c0a1907,0,0x1000000000000000000000000⟩ :=
  identify 89 0xfedcba8965732410 0x6532014 (by decide +kernel)
theorem n04189 : Solved ⟨10,0x6042302421120c0a1907,0,0x0⟩ :=
  identify 111 0xfebdca9836742501 0x6243051 (by decide +kernel)
theorem n04185 : Solved ⟨9,0x42302421120c0a1907,1,0x1000101100000000000000000⟩ :=
  fork (s:=⟨9,0x42302421120c0a1907,1,0x1000101100000000000000000⟩) (includeChild 68 n04186 (includeChild 72 n04187 (includeChild 80 n04188 (includeChild 96 n04189 (noneLeft _))))) (by decide +kernel)
theorem n04191 : Solved ⟨10,0x4844302421120c0a1907,0,0x1000100000000000000000000⟩ :=
  smaller 0x8967534201 0x6521430 8 (by decide +kernel)
theorem n04192 : Solved ⟨10,0x5044302421120c0a1907,0,0x1000000000000000000000000⟩ :=
  identify 57 0xfedcba8956723410 0x6531024 (by decide +kernel)
theorem n04193 : Solved ⟨10,0x6044302421120c0a1907,0,0x0⟩ :=
  identify 150 0xfebcda9824375601 0x6134052 (by decide +kernel)
theorem n04190 : Solved ⟨9,0x44302421120c0a1907,1,0x1000101000000000000000000⟩ :=
  fork (s:=⟨9,0x44302421120c0a1907,1,0x1000101000000000000000000⟩) (includeChild 72 n04191 (includeChild 80 n04192 (includeChild 96 n04193 (noneLeft _)))) (by decide +kernel)
theorem n04194 : Solved ⟨9,0x48302421120c0a1907,1,0x1000100000000000000000000⟩ :=
  smaller 0x867534201 0x6521430 8 (by decide +kernel)
theorem n04195 : Solved ⟨9,0x50302421120c0a1907,1,0x1000000000000000000000000⟩ :=
  smaller 0x867534201 0x6521430 8 (by decide +kernel)
theorem n04196 : Solved ⟨9,0x60302421120c0a1907,1,0x0⟩ :=
  fork (s:=⟨9,0x60302421120c0a1907,1,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n04178 : Solved ⟨8,0x302421120c0a1907,2,0x1000101160000000000000000⟩ :=
  fork (s:=⟨8,0x302421120c0a1907,2,0x1000101160000000000000000⟩) (includeChild 65 n04179 (includeChild 66 n04185 (includeChild 68 n04190 (includeChild 72 n04194 (includeChild 80 n04195 (includeChild 96 n04196 (noneLeft _))))))) (by decide +kernel)
theorem n04198 : Solved ⟨9,0x42412421120c0a1907,1,0x1000101100000000000000000⟩ :=
  smaller 0x658743210 0x5643210 6 (by decide +kernel)
theorem n04200 : Solved ⟨10,0x4844412421120c0a1907,0,0x1000100000000000000000000⟩ :=
  smaller 0x6598743210 0x5643210 7 (by decide +kernel)
theorem n04201 : Solved ⟨10,0x5044412421120c0a1907,0,0x1000000000000000000000000⟩ :=
  smaller 0x6598743210 0x5643210 7 (by decide +kernel)
theorem n04202 : Solved ⟨10,0x6044412421120c0a1907,0,0x0⟩ :=
  identify 628 0xdcefab4965872310 0x4561320 (by decide +kernel)
theorem n04199 : Solved ⟨9,0x44412421120c0a1907,1,0x1000101000000000000000000⟩ :=
  fork (s:=⟨9,0x44412421120c0a1907,1,0x1000101000000000000000000⟩) (includeChild 72 n04200 (includeChild 80 n04201 (includeChild 96 n04202 (noneLeft _)))) (by decide +kernel)
theorem n04203 : Solved ⟨9,0x48412421120c0a1907,1,0x1000100000000000000000000⟩ :=
  smaller 0x658734201 0x5621430 6 (by decide +kernel)
theorem n04205 : Solved ⟨10,0x6050412421120c0a1907,0,0x0⟩ :=
  identify 314 0xfcabed9872346510 0x6312540 (by decide +kernel)
theorem n04204 : Solved ⟨9,0x50412421120c0a1907,1,0x1000000000000000000000000⟩ :=
  fork (s:=⟨9,0x50412421120c0a1907,1,0x1000000000000000000000000⟩) (includeChild 96 n04205 (noneLeft _)) (by decide +kernel)
theorem n04206 : Solved ⟨9,0x60412421120c0a1907,1,0x0⟩ :=
  fork (s:=⟨9,0x60412421120c0a1907,1,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n04197 : Solved ⟨8,0x412421120c0a1907,2,0x1000101140000000000000000⟩ :=
  fork (s:=⟨8,0x412421120c0a1907,2,0x1000101140000000000000000⟩) (includeChild 66 n04198 (includeChild 68 n04199 (includeChild 72 n04203 (includeChild 80 n04204 (includeChild 96 n04206 (noneLeft _)))))) (by decide +kernel)
theorem n04209 : Solved ⟨10,0x4844422421120c0a1907,0,0x1000100000000000000000000⟩ :=
  identify 548 0xedcbfa5647982310 0x5460132 (by decide +kernel)
theorem n04210 : Solved ⟨10,0x5044422421120c0a1907,0,0x1000000000000000000000000⟩ :=
  identify 232 0xedfbca5697823410 0x5634012 (by decide +kernel)
theorem n04211 : Solved ⟨10,0x6044422421120c0a1907,0,0x0⟩ :=
  identify 815 0xdcfeba4987563210 0x4653021 (by decide +kernel)
theorem n04208 : Solved ⟨9,0x44422421120c0a1907,1,0x1000101000000000000000000⟩ :=
  fork (s:=⟨9,0x44422421120c0a1907,1,0x1000101000000000000000000⟩) (includeChild 72 n04209 (includeChild 80 n04210 (includeChild 96 n04211 (noneLeft _)))) (by decide +kernel)
theorem n04213 : Solved ⟨10,0x5048422421120c0a1907,0,0x1000000000000000000000000⟩ :=
  identify 595 0xedfcba6597843210 0x5642013 (by decide +kernel)
theorem n04214 : Solved ⟨10,0x6048422421120c0a1907,0,0x0⟩ :=
  identify 437 0xdcfbea4978635210 0x4625013 (by decide +kernel)
theorem n04212 : Solved ⟨9,0x48422421120c0a1907,1,0x1000100000000000000000000⟩ :=
  fork (s:=⟨9,0x48422421120c0a1907,1,0x1000100000000000000000000⟩) (includeChild 80 n04213 (includeChild 96 n04214 (noneLeft _))) (by decide +kernel)
theorem n04216 : Solved ⟨10,0x6050422421120c0a1907,0,0x0⟩ :=
  identify 323 0xfbcade8973625401 0x6230451 (by decide +kernel)
theorem n04215 : Solved ⟨9,0x50422421120c0a1907,1,0x1000000000000000000000000⟩ :=
  fork (s:=⟨9,0x50422421120c0a1907,1,0x1000000000000000000000000⟩) (includeChild 96 n04216 (noneLeft _)) (by decide +kernel)
theorem n04217 : Solved ⟨9,0x60422421120c0a1907,1,0x0⟩ :=
  fork (s:=⟨9,0x60422421120c0a1907,1,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n04207 : Solved ⟨8,0x422421120c0a1907,2,0x1000101100000000000000000⟩ :=
  fork (s:=⟨8,0x422421120c0a1907,2,0x1000101100000000000000000⟩) (includeChild 68 n04208 (includeChild 72 n04212 (includeChild 80 n04215 (includeChild 96 n04217 (noneLeft _))))) (by decide +kernel)
theorem n04220 : Solved ⟨10,0x5048442421120c0a1907,0,0x1000000000000000000000000⟩ :=
  identify 229 0xedfbca5698742301 0x5614032 (by decide +kernel)
theorem n04221 : Solved ⟨10,0x6048442421120c0a1907,0,0x0⟩ :=
  identify 629 0xdcfeba4978562310 0x4651023 (by decide +kernel)
theorem n04219 : Solved ⟨9,0x48442421120c0a1907,1,0x1000100000000000000000000⟩ :=
  fork (s:=⟨9,0x48442421120c0a1907,1,0x1000100000000000000000000⟩) (includeChild 80 n04220 (includeChild 96 n04221 (noneLeft _))) (by decide +kernel)
theorem n04223 : Solved ⟨10,0x6050442421120c0a1907,0,0x0⟩ :=
  identify 316 0xebcdfa9562438701 0x5134602 (by decide +kernel)
theorem n04222 : Solved ⟨9,0x50442421120c0a1907,1,0x1000000000000000000000000⟩ :=
  fork (s:=⟨9,0x50442421120c0a1907,1,0x1000000000000000000000000⟩) (includeChild 96 n04223 (noneLeft _)) (by decide +kernel)
theorem n04224 : Solved ⟨9,0x60442421120c0a1907,1,0x0⟩ :=
  fork (s:=⟨9,0x60442421120c0a1907,1,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n04218 : Solved ⟨8,0x442421120c0a1907,2,0x1000101000000000000000000⟩ :=
  fork (s:=⟨8,0x442421120c0a1907,2,0x1000101000000000000000000⟩) (includeChild 72 n04219 (includeChild 80 n04222 (includeChild 96 n04224 (noneLeft _)))) (by decide +kernel)
theorem n04227 : Solved ⟨10,0x6050482421120c0a1907,0,0x0⟩ :=
  identify 329 0xfbcaed9874263501 0x6120543 (by decide +kernel)
theorem n04226 : Solved ⟨9,0x50482421120c0a1907,1,0x1000000000000000000000000⟩ :=
  fork (s:=⟨9,0x50482421120c0a1907,1,0x1000000000000000000000000⟩) (includeChild 96 n04227 (noneLeft _)) (by decide +kernel)
theorem n04228 : Solved ⟨9,0x60482421120c0a1907,1,0x0⟩ :=
  fork (s:=⟨9,0x60482421120c0a1907,1,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n04225 : Solved ⟨8,0x482421120c0a1907,2,0x1000100000000000000000000⟩ :=
  fork (s:=⟨8,0x482421120c0a1907,2,0x1000100000000000000000000⟩) (includeChild 80 n04226 (includeChild 96 n04228 (noneLeft _))) (by decide +kernel)
theorem n04230 : Solved ⟨9,0x60502421120c0a1907,1,0x0⟩ :=
  fork (s:=⟨9,0x60502421120c0a1907,1,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n04229 : Solved ⟨8,0x502421120c0a1907,2,0x1000000000000000000000000⟩ :=
  fork (s:=⟨8,0x502421120c0a1907,2,0x1000000000000000000000000⟩) (includeChild 96 n04230 (noneLeft _)) (by decide +kernel)
theorem n04231 : Solved ⟨8,0x602421120c0a1907,2,0x0⟩ :=
  fork (s:=⟨8,0x602421120c0a1907,2,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n04176 : Solved ⟨7,0x2421120c0a1907,3,0x1000101160001010000000000⟩ :=
  fork (s:=⟨7,0x2421120c0a1907,3,0x1000101160001010000000000⟩) (includeChild 40 n04177 (includeChild 48 n04178 (includeChild 65 n04197 (includeChild 66 n04207 (includeChild 68 n04218 (includeChild 72 n04225 (includeChild 80 n04229 (includeChild 96 n04231 (noneLeft _))))))))) (by decide +kernel)
theorem n04232 : Solved ⟨7,0x2821120c0a1907,3,0x1000101160001000000000000⟩ :=
  smaller 0x6534201 0x6521430 6 (by decide +kernel)
theorem n04233 : Solved ⟨7,0x3021120c0a1907,3,0x1000101160000000000000000⟩ :=
  smaller 0x6534201 0x6521430 6 (by decide +kernel)
theorem n04235 : Solved ⟨8,0x424121120c0a1907,2,0x1000101100000000000000000⟩ :=
  smaller 0x57643210 0x5643210 6 (by decide +kernel)
theorem n04236 : Solved ⟨8,0x444121120c0a1907,2,0x1000101000000000000000000⟩ :=
  smaller 0x57643210 0x5643210 6 (by decide +kernel)
theorem n04237 : Solved ⟨8,0x484121120c0a1907,2,0x1000100000000000000000000⟩ :=
  smaller 0x57643210 0x5643210 6 (by decide +kernel)
theorem n04238 : Solved ⟨8,0x504121120c0a1907,2,0x1000000000000000000000000⟩ :=
  smaller 0x57643210 0x5643210 6 (by decide +kernel)
theorem n04239 : Solved ⟨8,0x604121120c0a1907,2,0x0⟩ :=
  fork (s:=⟨8,0x604121120c0a1907,2,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n04234 : Solved ⟨7,0x4121120c0a1907,3,0x1000101140000000000000000⟩ :=
  fork (s:=⟨7,0x4121120c0a1907,3,0x1000101140000000000000000⟩) (includeChild 66 n04235 (includeChild 68 n04236 (includeChild 72 n04237 (includeChild 80 n04238 (includeChild 96 n04239 (noneLeft _)))))) (by decide +kernel)
theorem n04243 : Solved ⟨10,0x5048444221120c0a1907,0,0x1000000000000000000000000⟩ :=
  identify 536 0xfedcba5947368210 0x5420613 (by decide +kernel)
theorem n04244 : Solved ⟨10,0x6048444221120c0a1907,0,0x0⟩ :=
  identify 550 0xfedcba5943726810 0x5420136 (by decide +kernel)
theorem n04242 : Solved ⟨9,0x48444221120c0a1907,1,0x1000100000000000000000000⟩ :=
  fork (s:=⟨9,0x48444221120c0a1907,1,0x1000100000000000000000000⟩) (includeChild 80 n04243 (includeChild 96 n04244 (noneLeft _))) (by decide +kernel)
theorem n04246 : Solved ⟨10,0x6050444221120c0a1907,0,0x0⟩ :=
  identify 238 0xfebdca5937482601 0x5243016 (by decide +kernel)
theorem n04245 : Solved ⟨9,0x50444221120c0a1907,1,0x1000000000000000000000000⟩ :=
  fork (s:=⟨9,0x50444221120c0a1907,1,0x1000000000000000000000000⟩) (includeChild 96 n04246 (noneLeft _)) (by decide +kernel)
theorem n04247 : Solved ⟨9,0x60444221120c0a1907,1,0x0⟩ :=
  fork (s:=⟨9,0x60444221120c0a1907,1,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n04241 : Solved ⟨8,0x444221120c0a1907,2,0x1000101000000000000000000⟩ :=
  fork (s:=⟨8,0x444221120c0a1907,2,0x1000101000000000000000000⟩) (includeChild 72 n04242 (includeChild 80 n04245 (includeChild 96 n04247 (noneLeft _)))) (by decide +kernel)
theorem n04249 : Solved ⟨9,0x50484221120c0a1907,1,0x1000000000000000000000000⟩ :=
  smaller 0x687534201 0x6521430 7 (by decide +kernel)
theorem n04250 : Solved ⟨9,0x60484221120c0a1907,1,0x0⟩ :=
  fork (s:=⟨9,0x60484221120c0a1907,1,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n04248 : Solved ⟨8,0x484221120c0a1907,2,0x1000100000000000000000000⟩ :=
  fork (s:=⟨8,0x484221120c0a1907,2,0x1000100000000000000000000⟩) (includeChild 80 n04249 (includeChild 96 n04250 (noneLeft _))) (by decide +kernel)
theorem n04252 : Solved ⟨9,0x60504221120c0a1907,1,0x0⟩ :=
  fork (s:=⟨9,0x60504221120c0a1907,1,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n04251 : Solved ⟨8,0x504221120c0a1907,2,0x1000000000000000000000000⟩ :=
  fork (s:=⟨8,0x504221120c0a1907,2,0x1000000000000000000000000⟩) (includeChild 96 n04252 (noneLeft _)) (by decide +kernel)
theorem n04253 : Solved ⟨8,0x604221120c0a1907,2,0x0⟩ :=
  fork (s:=⟨8,0x604221120c0a1907,2,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n04240 : Solved ⟨7,0x4221120c0a1907,3,0x1000101100000000000000000⟩ :=
  fork (s:=⟨7,0x4221120c0a1907,3,0x1000101100000000000000000⟩) (includeChild 68 n04241 (includeChild 72 n04248 (includeChild 80 n04251 (includeChild 96 n04253 (noneLeft _))))) (by decide +kernel)
theorem n04255 : Solved ⟨8,0x484421120c0a1907,2,0x1000100000000000000000000⟩ :=
  smaller 0x67534201 0x6521430 6 (by decide +kernel)
theorem n04257 : Solved ⟨9,0x60504421120c0a1907,1,0x0⟩ :=
  fork (s:=⟨9,0x60504421120c0a1907,1,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n04256 : Solved ⟨8,0x504421120c0a1907,2,0x1000000000000000000000000⟩ :=
  fork (s:=⟨8,0x504421120c0a1907,2,0x1000000000000000000000000⟩) (includeChild 96 n04257 (noneLeft _)) (by decide +kernel)
theorem n04258 : Solved ⟨8,0x604421120c0a1907,2,0x0⟩ :=
  fork (s:=⟨8,0x604421120c0a1907,2,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n04254 : Solved ⟨7,0x4421120c0a1907,3,0x1000101000000000000000000⟩ :=
  fork (s:=⟨7,0x4421120c0a1907,3,0x1000101000000000000000000⟩) (includeChild 72 n04255 (includeChild 80 n04256 (includeChild 96 n04258 (noneLeft _)))) (by decide +kernel)
theorem n04259 : Solved ⟨7,0x4821120c0a1907,3,0x1000100000000000000000000⟩ :=
  smaller 0x6534201 0x6521430 6 (by decide +kernel)
theorem n04260 : Solved ⟨7,0x5021120c0a1907,3,0x1000000000000000000000000⟩ :=
  smaller 0x6534201 0x6521430 6 (by decide +kernel)
theorem n04261 : Solved ⟨7,0x6021120c0a1907,3,0x0⟩ :=
  fork (s:=⟨7,0x6021120c0a1907,3,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n04080 : Solved ⟨6,0x21120c0a1907,4,0x1000101160001011400000000⟩ :=
  fork (s:=⟨6,0x21120c0a1907,4,0x1000101160001011400000000⟩) (includeChild 34 n04081 (includeChild 36 n04176 (includeChild 40 n04232 (includeChild 48 n04233 (includeChild 65 n04234 (includeChild 66 n04240 (includeChild 68 n04254 (includeChild 72 n04259 (includeChild 80 n04260 (includeChild 96 n04261 (noneLeft _))))))))))) (by decide +kernel)
theorem n04266 : Solved ⟨10,0x4130282422120c0a1907,0,0x1000101140000000000000000⟩ :=
  smaller 0x8765943210 0x5643210 5 (by decide +kernel)
theorem n04267 : Solved ⟨10,0x4230282422120c0a1907,0,0x1000101100000000000000000⟩ :=
  overfull 1 (by decide +kernel)
theorem n04268 : Solved ⟨10,0x4430282422120c0a1907,0,0x1000101000000000000000000⟩ :=
  identify 39 0xfedbac9845762310 0x6045132 (by decide +kernel)
theorem n04269 : Solved ⟨10,0x4830282422120c0a1907,0,0x1000100000000000000000000⟩ :=
  overfull 3 (by decide +kernel)
theorem n04270 : Solved ⟨10,0x5030282422120c0a1907,0,0x1000000000000000000000000⟩ :=
  smaller 0x9658734201 0x6521430 9 (by decide +kernel)
theorem n04271 : Solved ⟨10,0x6030282422120c0a1907,0,0x0⟩ :=
  overfull 5 (by decide +kernel)
theorem n04265 : Solved ⟨9,0x30282422120c0a1907,1,0x1000101160000000000000000⟩ :=
  fork (s:=⟨9,0x30282422120c0a1907,1,0x1000101160000000000000000⟩) (includeChild 65 n04266 (includeChild 66 n04267 (includeChild 68 n04268 (includeChild 72 n04269 (includeChild 80 n04270 (includeChild 96 n04271 (noneLeft _))))))) (by decide +kernel)
theorem n04272 : Solved ⟨9,0x41282422120c0a1907,1,0x1000101140000000000000000⟩ :=
  smaller 0x765843210 0x5643210 5 (by decide +kernel)
theorem n04273 : Solved ⟨9,0x42282422120c0a1907,1,0x1000101100000000000000000⟩ :=
  overfull 1 (by decide +kernel)
theorem n04275 : Solved ⟨10,0x4844282422120c0a1907,0,0x1000100000000000000000000⟩ :=
  overfull 3 (by decide +kernel)
theorem n04276 : Solved ⟨10,0x5044282422120c0a1907,0,0x1000000000000000000000000⟩ :=
  identify 551 0xfebadc9857642310 0x6054132 (by decide +kernel)
theorem n04277 : Solved ⟨10,0x6044282422120c0a1907,0,0x0⟩ :=
  identify 178 0xfedcba9842573610 0x6401352 (by decide +kernel)
theorem n04274 : Solved ⟨9,0x44282422120c0a1907,1,0x1000101000000000000000000⟩ :=
  fork (s:=⟨9,0x44282422120c0a1907,1,0x1000101000000000000000000⟩) (includeChild 72 n04275 (includeChild 80 n04276 (includeChild 96 n04277 (noneLeft _)))) (by decide +kernel)
theorem n04278 : Solved ⟨9,0x48282422120c0a1907,1,0x1000100000000000000000000⟩ :=
  overfull 3 (by decide +kernel)
theorem n04280 : Solved ⟨10,0x6050282422120c0a1907,0,0x0⟩ :=
  identify 574 0xfebacd8936427501 0x6024315 (by decide +kernel)
theorem n04279 : Solved ⟨9,0x50282422120c0a1907,1,0x1000000000000000000000000⟩ :=
  fork (s:=⟨9,0x50282422120c0a1907,1,0x1000000000000000000000000⟩) (includeChild 96 n04280 (noneLeft _)) (by decide +kernel)
theorem n04281 : Solved ⟨9,0x60282422120c0a1907,1,0x0⟩ :=
  fork (s:=⟨9,0x60282422120c0a1907,1,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n04264 : Solved ⟨8,0x282422120c0a1907,2,0x1000101160001000000000000⟩ :=
  fork (s:=⟨8,0x282422120c0a1907,2,0x1000101160001000000000000⟩) (includeChild 48 n04265 (includeChild 65 n04272 (includeChild 66 n04273 (includeChild 68 n04274 (includeChild 72 n04278 (includeChild 80 n04279 (includeChild 96 n04281 (noneLeft _)))))))) (by decide +kernel)
theorem n04283 : Solved ⟨9,0x41302422120c0a1907,1,0x1000101140000000000000000⟩ :=
  smaller 0x765843210 0x5643210 5 (by decide +kernel)
theorem n04284 : Solved ⟨9,0x42302422120c0a1907,1,0x1000101100000000000000000⟩ :=
  overfull 1 (by decide +kernel)
theorem n04286 : Solved ⟨10,0x4844302422120c0a1907,0,0x1000100000000000000000000⟩ :=
  identify 124 0xfebadc8975642310 0x6054123 (by decide +kernel)
theorem n04287 : Solved ⟨10,0x5044302422120c0a1907,0,0x1000000000000000000000000⟩ :=
  identify 123 0xfebadc8956723410 0x6053124 (by decide +kernel)
theorem n04288 : Solved ⟨10,0x6044302422120c0a1907,0,0x0⟩ :=
  identify 186 0xfebacd9823475610 0x6034152 (by decide +kernel)
theorem n04285 : Solved ⟨9,0x44302422120c0a1907,1,0x1000101000000000000000000⟩ :=
  fork (s:=⟨9,0x44302422120c0a1907,1,0x1000101000000000000000000⟩) (includeChild 72 n04286 (includeChild 80 n04287 (includeChild 96 n04288 (noneLeft _)))) (by decide +kernel)
theorem n04290 : Solved ⟨10,0x5048302422120c0a1907,0,0x1000000000000000000000000⟩ :=
  identify 136 0xfebadc8965732401 0x6052134 (by decide +kernel)
theorem n04291 : Solved ⟨10,0x6048302422120c0a1907,0,0x0⟩ :=
  identify 166 0xfebadc9847635210 0x6042153 (by decide +kernel)
theorem n04289 : Solved ⟨9,0x48302422120c0a1907,1,0x1000100000000000000000000⟩ :=
  fork (s:=⟨9,0x48302422120c0a1907,1,0x1000100000000000000000000⟩) (includeChild 80 n04290 (includeChild 96 n04291 (noneLeft _))) (by decide +kernel)
theorem n04293 : Solved ⟨10,0x6050302422120c0a1907,0,0x0⟩ :=
  identify 168 0xfebadc9832654710 0x6032154 (by decide +kernel)
theorem n04292 : Solved ⟨9,0x50302422120c0a1907,1,0x1000000000000000000000000⟩ :=
  fork (s:=⟨9,0x50302422120c0a1907,1,0x1000000000000000000000000⟩) (includeChild 96 n04293 (noneLeft _)) (by decide +kernel)
theorem n04294 : Solved ⟨9,0x60302422120c0a1907,1,0x0⟩ :=
  fork (s:=⟨9,0x60302422120c0a1907,1,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n04282 : Solved ⟨8,0x302422120c0a1907,2,0x1000101160000000000000000⟩ :=
  fork (s:=⟨8,0x302422120c0a1907,2,0x1000101160000000000000000⟩) (includeChild 65 n04283 (includeChild 66 n04284 (includeChild 68 n04285 (includeChild 72 n04289 (includeChild 80 n04292 (includeChild 96 n04294 (noneLeft _))))))) (by decide +kernel)
theorem n04295 : Solved ⟨8,0x412422120c0a1907,2,0x1000101140000000000000000⟩ :=
  smaller 0x65743210 0x5643210 5 (by decide +kernel)
theorem n04296 : Solved ⟨8,0x422422120c0a1907,2,0x1000101100000000000000000⟩ :=
  overfull 1 (by decide +kernel)
theorem n04299 : Solved ⟨10,0x5048442422120c0a1907,0,0x1000000000000000000000000⟩ :=
  smaller 0x6579834201 0x5621430 7 (by decide +kernel)
theorem n04300 : Solved ⟨10,0x6048442422120c0a1907,0,0x0⟩ :=
  identify 993 0xdcbafe4978653210 0x4065213 (by decide +kernel)
theorem n04298 : Solved ⟨9,0x48442422120c0a1907,1,0x1000100000000000000000000⟩ :=
  fork (s:=⟨9,0x48442422120c0a1907,1,0x1000100000000000000000000⟩) (includeChild 80 n04299 (includeChild 96 n04300 (noneLeft _))) (by decide +kernel)
theorem n04302 : Solved ⟨10,0x6050442422120c0a1907,0,0x0⟩ :=
  identify 843 0xbaefcd9568723410 0x563412 (by decide +kernel)
theorem n04301 : Solved ⟨9,0x50442422120c0a1907,1,0x1000000000000000000000000⟩ :=
  fork (s:=⟨9,0x50442422120c0a1907,1,0x1000000000000000000000000⟩) (includeChild 96 n04302 (noneLeft _)) (by decide +kernel)
theorem n04303 : Solved ⟨9,0x60442422120c0a1907,1,0x0⟩ :=
  fork (s:=⟨9,0x60442422120c0a1907,1,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n04297 : Solved ⟨8,0x442422120c0a1907,2,0x1000101000000000000000000⟩ :=
  fork (s:=⟨8,0x442422120c0a1907,2,0x1000101000000000000000000⟩) (includeChild 72 n04298 (includeChild 80 n04301 (includeChild 96 n04303 (noneLeft _)))) (by decide +kernel)
theorem n04306 : Solved ⟨10,0x6050482422120c0a1907,0,0x0⟩ :=
  identify 773 0xbaefdc9658743210 0x564213 (by decide +kernel)
theorem n04305 : Solved ⟨9,0x50482422120c0a1907,1,0x1000000000000000000000000⟩ :=
  fork (s:=⟨9,0x50482422120c0a1907,1,0x1000000000000000000000000⟩) (includeChild 96 n04306 (noneLeft _)) (by decide +kernel)
theorem n04307 : Solved ⟨9,0x60482422120c0a1907,1,0x0⟩ :=
  fork (s:=⟨9,0x60482422120c0a1907,1,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n04304 : Solved ⟨8,0x482422120c0a1907,2,0x1000100000000000000000000⟩ :=
  fork (s:=⟨8,0x482422120c0a1907,2,0x1000100000000000000000000⟩) (includeChild 80 n04305 (includeChild 96 n04307 (noneLeft _))) (by decide +kernel)
theorem n04309 : Solved ⟨9,0x60502422120c0a1907,1,0x0⟩ :=
  fork (s:=⟨9,0x60502422120c0a1907,1,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n04308 : Solved ⟨8,0x502422120c0a1907,2,0x1000000000000000000000000⟩ :=
  fork (s:=⟨8,0x502422120c0a1907,2,0x1000000000000000000000000⟩) (includeChild 96 n04309 (noneLeft _)) (by decide +kernel)
theorem n04310 : Solved ⟨8,0x602422120c0a1907,2,0x0⟩ :=
  fork (s:=⟨8,0x602422120c0a1907,2,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n04263 : Solved ⟨7,0x2422120c0a1907,3,0x1000101160001010000000000⟩ :=
  fork (s:=⟨7,0x2422120c0a1907,3,0x1000101160001010000000000⟩) (includeChild 40 n04264 (includeChild 48 n04282 (includeChild 65 n04295 (includeChild 66 n04296 (includeChild 68 n04297 (includeChild 72 n04304 (includeChild 80 n04308 (includeChild 96 n04310 (noneLeft _))))))))) (by decide +kernel)
theorem n04312 : Solved ⟨8,0x302822120c0a1907,2,0x1000101160000000000000000⟩ :=
  smaller 0x57634201 0x6521430 6 (by decide +kernel)
theorem n04313 : Solved ⟨8,0x412822120c0a1907,2,0x1000101140000000000000000⟩ :=
  smaller 0x65743210 0x5643210 5 (by decide +kernel)
theorem n04314 : Solved ⟨8,0x422822120c0a1907,2,0x1000101100000000000000000⟩ :=
  overfull 1 (by decide +kernel)
theorem n04316 : Solved ⟨9,0x48442822120c0a1907,1,0x1000100000000000000000000⟩ :=
  overfull 3 (by decide +kernel)
theorem n04318 : Solved ⟨10,0x6050442822120c0a1907,0,0x0⟩ :=
  identify 767 0xbaefdc9568743210 0x564213 (by decide +kernel)
theorem n04317 : Solved ⟨9,0x50442822120c0a1907,1,0x1000000000000000000000000⟩ :=
  fork (s:=⟨9,0x50442822120c0a1907,1,0x1000000000000000000000000⟩) (includeChild 96 n04318 (noneLeft _)) (by decide +kernel)
theorem n04319 : Solved ⟨9,0x60442822120c0a1907,1,0x0⟩ :=
  fork (s:=⟨9,0x60442822120c0a1907,1,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n04315 : Solved ⟨8,0x442822120c0a1907,2,0x1000101000000000000000000⟩ :=
  fork (s:=⟨8,0x442822120c0a1907,2,0x1000101000000000000000000⟩) (includeChild 72 n04316 (includeChild 80 n04317 (includeChild 96 n04319 (noneLeft _)))) (by decide +kernel)
theorem n04320 : Solved ⟨8,0x482822120c0a1907,2,0x1000100000000000000000000⟩ :=
  overfull 3 (by decide +kernel)
theorem n04321 : Solved ⟨8,0x502822120c0a1907,2,0x1000000000000000000000000⟩ :=
  smaller 0x75634201 0x6521430 7 (by decide +kernel)
theorem n04322 : Solved ⟨8,0x602822120c0a1907,2,0x0⟩ :=
  fork (s:=⟨8,0x602822120c0a1907,2,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n04311 : Solved ⟨7,0x2822120c0a1907,3,0x1000101160001000000000000⟩ :=
  fork (s:=⟨7,0x2822120c0a1907,3,0x1000101160001000000000000⟩) (includeChild 48 n04312 (includeChild 65 n04313 (includeChild 66 n04314 (includeChild 68 n04315 (includeChild 72 n04320 (includeChild 80 n04321 (includeChild 96 n04322 (noneLeft _)))))))) (by decide +kernel)
theorem n04324 : Solved ⟨8,0x413022120c0a1907,2,0x1000101140000000000000000⟩ :=
  smaller 0x65743210 0x5643210 5 (by decide +kernel)
theorem n04325 : Solved ⟨8,0x423022120c0a1907,2,0x1000101100000000000000000⟩ :=
  overfull 1 (by decide +kernel)
theorem n04328 : Solved ⟨10,0x5048443022120c0a1907,0,0x1000000000000000000000000⟩ :=
  smaller 0x5679834201 0x5621430 6 (by decide +kernel)
theorem n04329 : Solved ⟨10,0x6048443022120c0a1907,0,0x0⟩ :=
  identify 772 0xbafedc9786543210 0x654213 (by decide +kernel)
theorem n04327 : Solved ⟨9,0x48443022120c0a1907,1,0x1000100000000000000000000⟩ :=
  fork (s:=⟨9,0x48443022120c0a1907,1,0x1000100000000000000000000⟩) (includeChild 80 n04328 (includeChild 96 n04329 (noneLeft _))) (by decide +kernel)
theorem n04331 : Solved ⟨10,0x6050443022120c0a1907,0,0x0⟩ :=
  identify 765 0xbaefdc9567832410 0x563214 (by decide +kernel)
theorem n04330 : Solved ⟨9,0x50443022120c0a1907,1,0x1000000000000000000000000⟩ :=
  fork (s:=⟨9,0x50443022120c0a1907,1,0x1000000000000000000000000⟩) (includeChild 96 n04331 (noneLeft _)) (by decide +kernel)
theorem n04332 : Solved ⟨9,0x60443022120c0a1907,1,0x0⟩ :=
  fork (s:=⟨9,0x60443022120c0a1907,1,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n04326 : Solved ⟨8,0x443022120c0a1907,2,0x1000101000000000000000000⟩ :=
  fork (s:=⟨8,0x443022120c0a1907,2,0x1000101000000000000000000⟩) (includeChild 72 n04327 (includeChild 80 n04330 (includeChild 96 n04332 (noneLeft _)))) (by decide +kernel)
theorem n04334 : Solved ⟨9,0x50483022120c0a1907,1,0x1000000000000000000000000⟩ :=
  smaller 0x568734201 0x5621430 6 (by decide +kernel)
theorem n04335 : Solved ⟨9,0x60483022120c0a1907,1,0x0⟩ :=
  fork (s:=⟨9,0x60483022120c0a1907,1,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n04333 : Solved ⟨8,0x483022120c0a1907,2,0x1000100000000000000000000⟩ :=
  fork (s:=⟨8,0x483022120c0a1907,2,0x1000100000000000000000000⟩) (includeChild 80 n04334 (includeChild 96 n04335 (noneLeft _))) (by decide +kernel)
theorem n04337 : Solved ⟨9,0x60503022120c0a1907,1,0x0⟩ :=
  fork (s:=⟨9,0x60503022120c0a1907,1,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n04336 : Solved ⟨8,0x503022120c0a1907,2,0x1000000000000000000000000⟩ :=
  fork (s:=⟨8,0x503022120c0a1907,2,0x1000000000000000000000000⟩) (includeChild 96 n04337 (noneLeft _)) (by decide +kernel)
theorem n04338 : Solved ⟨8,0x603022120c0a1907,2,0x0⟩ :=
  fork (s:=⟨8,0x603022120c0a1907,2,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n04323 : Solved ⟨7,0x3022120c0a1907,3,0x1000101160000000000000000⟩ :=
  fork (s:=⟨7,0x3022120c0a1907,3,0x1000101160000000000000000⟩) (includeChild 65 n04324 (includeChild 66 n04325 (includeChild 68 n04326 (includeChild 72 n04333 (includeChild 80 n04336 (includeChild 96 n04338 (noneLeft _))))))) (by decide +kernel)
theorem n04339 : Solved ⟨7,0x4122120c0a1907,3,0x1000101140000000000000000⟩ :=
  smaller 0x5643210 0x5643210 5 (by decide +kernel)
theorem n04340 : Solved ⟨7,0x4222120c0a1907,3,0x1000101100000000000000000⟩ :=
  overfull 1 (by decide +kernel)
theorem n04342 : Solved ⟨8,0x484422120c0a1907,2,0x1000100000000000000000000⟩ :=
  smaller 0x56734201 0x5621430 6 (by decide +kernel)
theorem n04344 : Solved ⟨9,0x60504422120c0a1907,1,0x0⟩ :=
  fork (s:=⟨9,0x60504422120c0a1907,1,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n04343 : Solved ⟨8,0x504422120c0a1907,2,0x1000000000000000000000000⟩ :=
  fork (s:=⟨8,0x504422120c0a1907,2,0x1000000000000000000000000⟩) (includeChild 96 n04344 (noneLeft _)) (by decide +kernel)
theorem n04345 : Solved ⟨8,0x604422120c0a1907,2,0x0⟩ :=
  fork (s:=⟨8,0x604422120c0a1907,2,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n04341 : Solved ⟨7,0x4422120c0a1907,3,0x1000101000000000000000000⟩ :=
  fork (s:=⟨7,0x4422120c0a1907,3,0x1000101000000000000000000⟩) (includeChild 72 n04342 (includeChild 80 n04343 (includeChild 96 n04345 (noneLeft _)))) (by decide +kernel)
theorem n04347 : Solved ⟨8,0x504822120c0a1907,2,0x1000000000000000000000000⟩ :=
  smaller 0x57634201 0x5621430 6 (by decide +kernel)
theorem n04348 : Solved ⟨8,0x604822120c0a1907,2,0x0⟩ :=
  fork (s:=⟨8,0x604822120c0a1907,2,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n04346 : Solved ⟨7,0x4822120c0a1907,3,0x1000100000000000000000000⟩ :=
  fork (s:=⟨7,0x4822120c0a1907,3,0x1000100000000000000000000⟩) (includeChild 80 n04347 (includeChild 96 n04348 (noneLeft _))) (by decide +kernel)
theorem n04350 : Solved ⟨8,0x605022120c0a1907,2,0x0⟩ :=
  fork (s:=⟨8,0x605022120c0a1907,2,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n04349 : Solved ⟨7,0x5022120c0a1907,3,0x1000000000000000000000000⟩ :=
  fork (s:=⟨7,0x5022120c0a1907,3,0x1000000000000000000000000⟩) (includeChild 96 n04350 (noneLeft _)) (by decide +kernel)
theorem n04351 : Solved ⟨7,0x6022120c0a1907,3,0x0⟩ :=
  fork (s:=⟨7,0x6022120c0a1907,3,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n04262 : Solved ⟨6,0x22120c0a1907,4,0x1000101160001011000000000⟩ :=
  fork (s:=⟨6,0x22120c0a1907,4,0x1000101160001011000000000⟩) (includeChild 36 n04263 (includeChild 40 n04311 (includeChild 48 n04323 (includeChild 65 n04339 (includeChild 66 n04340 (includeChild 68 n04341 (includeChild 72 n04346 (includeChild 80 n04349 (includeChild 96 n04351 (noneLeft _)))))))))) (by decide +kernel)
theorem n04353 : Solved ⟨7,0x2824120c0a1907,3,0x1000101160001000000000000⟩ :=
  smaller 0x5634201 0x6521430 5 (by decide +kernel)
theorem n04355 : Solved ⟨8,0x413024120c0a1907,2,0x1000101140000000000000000⟩ :=
  smaller 0x65743210 0x5643210 5 (by decide +kernel)
theorem n04356 : Solved ⟨8,0x423024120c0a1907,2,0x1000101100000000000000000⟩ :=
  smaller 0x65743210 0x5643210 5 (by decide +kernel)
theorem n04358 : Solved ⟨9,0x48443024120c0a1907,1,0x1000100000000000000000000⟩ :=
  smaller 0x658743210 0x5643210 6 (by decide +kernel)
theorem n04360 : Solved ⟨10,0x6050443024120c0a1907,0,0x0⟩ :=
  identify 764 0xbaefdc9567823410 0x563124 (by decide +kernel)
theorem n04359 : Solved ⟨9,0x50443024120c0a1907,1,0x1000000000000000000000000⟩ :=
  fork (s:=⟨9,0x50443024120c0a1907,1,0x1000000000000000000000000⟩) (includeChild 96 n04360 (noneLeft _)) (by decide +kernel)
theorem n04361 : Solved ⟨9,0x60443024120c0a1907,1,0x0⟩ :=
  fork (s:=⟨9,0x60443024120c0a1907,1,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n04357 : Solved ⟨8,0x443024120c0a1907,2,0x1000101000000000000000000⟩ :=
  fork (s:=⟨8,0x443024120c0a1907,2,0x1000101000000000000000000⟩) (includeChild 72 n04358 (includeChild 80 n04359 (includeChild 96 n04361 (noneLeft _)))) (by decide +kernel)
theorem n04362 : Solved ⟨8,0x483024120c0a1907,2,0x1000100000000000000000000⟩ :=
  smaller 0x75634201 0x6521430 7 (by decide +kernel)
theorem n04363 : Solved ⟨8,0x503024120c0a1907,2,0x1000000000000000000000000⟩ :=
  smaller 0x75634201 0x6521430 7 (by decide +kernel)
theorem n04364 : Solved ⟨8,0x603024120c0a1907,2,0x0⟩ :=
  fork (s:=⟨8,0x603024120c0a1907,2,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n04354 : Solved ⟨7,0x3024120c0a1907,3,0x1000101160000000000000000⟩ :=
  fork (s:=⟨7,0x3024120c0a1907,3,0x1000101160000000000000000⟩) (includeChild 65 n04355 (includeChild 66 n04356 (includeChild 68 n04357 (includeChild 72 n04362 (includeChild 80 n04363 (includeChild 96 n04364 (noneLeft _))))))) (by decide +kernel)
theorem n04365 : Solved ⟨7,0x4124120c0a1907,3,0x1000101140000000000000000⟩ :=
  smaller 0x5643210 0x5643210 5 (by decide +kernel)
theorem n04366 : Solved ⟨7,0x4224120c0a1907,3,0x1000101100000000000000000⟩ :=
  smaller 0x5643210 0x5643210 5 (by decide +kernel)
theorem n04368 : Solved ⟨8,0x484424120c0a1907,2,0x1000100000000000000000000⟩ :=
  smaller 0x57643210 0x5643210 6 (by decide +kernel)
theorem n04369 : Solved ⟨8,0x504424120c0a1907,2,0x1000000000000000000000000⟩ :=
  smaller 0x57643210 0x5643210 6 (by decide +kernel)
theorem n04370 : Solved ⟨8,0x604424120c0a1907,2,0x0⟩ :=
  fork (s:=⟨8,0x604424120c0a1907,2,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n04367 : Solved ⟨7,0x4424120c0a1907,3,0x1000101000000000000000000⟩ :=
  fork (s:=⟨7,0x4424120c0a1907,3,0x1000101000000000000000000⟩) (includeChild 72 n04368 (includeChild 80 n04369 (includeChild 96 n04370 (noneLeft _)))) (by decide +kernel)
theorem n04371 : Solved ⟨7,0x4824120c0a1907,3,0x1000100000000000000000000⟩ :=
  smaller 0x5634201 0x5621430 5 (by decide +kernel)
theorem n04373 : Solved ⟨8,0x605024120c0a1907,2,0x0⟩ :=
  fork (s:=⟨8,0x605024120c0a1907,2,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n04372 : Solved ⟨7,0x5024120c0a1907,3,0x1000000000000000000000000⟩ :=
  fork (s:=⟨7,0x5024120c0a1907,3,0x1000000000000000000000000⟩) (includeChild 96 n04373 (noneLeft _)) (by decide +kernel)
theorem n04374 : Solved ⟨7,0x6024120c0a1907,3,0x0⟩ :=
  fork (s:=⟨7,0x6024120c0a1907,3,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n04352 : Solved ⟨6,0x24120c0a1907,4,0x1000101160001010000000000⟩ :=
  fork (s:=⟨6,0x24120c0a1907,4,0x1000101160001010000000000⟩) (includeChild 40 n04353 (includeChild 48 n04354 (includeChild 65 n04365 (includeChild 66 n04366 (includeChild 68 n04367 (includeChild 72 n04371 (includeChild 80 n04372 (includeChild 96 n04374 (noneLeft _))))))))) (by decide +kernel)
theorem n04375 : Solved ⟨6,0x28120c0a1907,4,0x1000101160001000000000000⟩ :=
  smaller 0x534201 0x6521430 5 (by decide +kernel)
theorem n04376 : Solved ⟨6,0x30120c0a1907,4,0x1000101160000000000000000⟩ :=
  smaller 0x534201 0x6521430 5 (by decide +kernel)
theorem n04377 : Solved ⟨6,0x41120c0a1907,4,0x1000101140000000000000000⟩ :=
  smaller 0x543210 0x5643210 5 (by decide +kernel)
end Prism.Frontier
end

section
set_option genInjectivity false
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 16384
namespace Prism.Frontier
theorem n04378 : Solved ⟨6,0x42120c0a1907,4,0x1000101100000000000000000⟩ :=
  smaller 0x543210 0x5643210 5 (by decide +kernel)
theorem n04379 : Solved ⟨6,0x44120c0a1907,4,0x1000101000000000000000000⟩ :=
  smaller 0x543210 0x5643210 5 (by decide +kernel)
theorem n04380 : Solved ⟨6,0x48120c0a1907,4,0x1000100000000000000000000⟩ :=
  smaller 0x543210 0x5643210 5 (by decide +kernel)
theorem n04381 : Solved ⟨6,0x50120c0a1907,4,0x1000000000000000000000000⟩ :=
  smaller 0x543210 0x5643210 5 (by decide +kernel)
theorem n04382 : Solved ⟨6,0x60120c0a1907,4,0x0⟩ :=
  fork (s:=⟨6,0x60120c0a1907,4,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n04383 : Solved ⟨5,0x140c0a1907,5,0x1000101160001011600000000⟩ :=
  smaller 0x42310 0x6543120 4 (by decide +kernel)
theorem n04388 : Solved ⟨9,0x30282422210c0a1907,1,0x1000101160000000000000000⟩ :=
  overfull 5 (by decide +kernel)
theorem n04390 : Solved ⟨10,0x4241282422210c0a1907,0,0x1000101100000000000000000⟩ :=
  identify 190 0xdcbfea9863574210 0x4625130 (by decide +kernel)
theorem n04391 : Solved ⟨10,0x4441282422210c0a1907,0,0x1000101000000000000000000⟩ :=
  smaller 0x9875642310 0x6543120 9 (by decide +kernel)
theorem n04392 : Solved ⟨10,0x4841282422210c0a1907,0,0x1000100000000000000000000⟩ :=
  overfull 3 (by decide +kernel)
theorem n04393 : Solved ⟨10,0x5041282422210c0a1907,0,0x1000000000000000000000000⟩ :=
  identify 950 0xfedcba9863527410 0x6421530 (by decide +kernel)
theorem n04394 : Solved ⟨10,0x6041282422210c0a1907,0,0x0⟩ :=
  overfull 5 (by decide +kernel)
theorem n04389 : Solved ⟨9,0x41282422210c0a1907,1,0x1000101140000000000000000⟩ :=
  fork (s:=⟨9,0x41282422210c0a1907,1,0x1000101140000000000000000⟩) (includeChild 66 n04390 (includeChild 68 n04391 (includeChild 72 n04392 (includeChild 80 n04393 (includeChild 96 n04394 (noneLeft _)))))) (by decide +kernel)
theorem n04396 : Solved ⟨10,0x4442282422210c0a1907,0,0x1000101000000000000000000⟩ :=
  identify 889 0xdcbfea9846573210 0x4605213 (by decide +kernel)
theorem n04397 : Solved ⟨10,0x4842282422210c0a1907,0,0x1000100000000000000000000⟩ :=
  overfull 3 (by decide +kernel)
theorem n04398 : Solved ⟨10,0x5042282422210c0a1907,0,0x1000000000000000000000000⟩ :=
  identify 953 0xfedcba9863475210 0x6420531 (by decide +kernel)
theorem n04399 : Solved ⟨10,0x6042282422210c0a1907,0,0x0⟩ :=
  overfull 5 (by decide +kernel)
theorem n04395 : Solved ⟨9,0x42282422210c0a1907,1,0x1000101100000000000000000⟩ :=
  fork (s:=⟨9,0x42282422210c0a1907,1,0x1000101100000000000000000⟩) (includeChild 68 n04396 (includeChild 72 n04397 (includeChild 80 n04398 (includeChild 96 n04399 (noneLeft _))))) (by decide +kernel)
theorem n04400 : Solved ⟨9,0x44282422210c0a1907,1,0x1000101000000000000000000⟩ :=
  smaller 0x875642310 0x6543120 8 (by decide +kernel)
theorem n04401 : Solved ⟨9,0x48282422210c0a1907,1,0x1000100000000000000000000⟩ :=
  overfull 3 (by decide +kernel)
theorem n04403 : Solved ⟨10,0x6050282422210c0a1907,0,0x0⟩ :=
  overfull 5 (by decide +kernel)
theorem n04402 : Solved ⟨9,0x50282422210c0a1907,1,0x1000000000000000000000000⟩ :=
  fork (s:=⟨9,0x50282422210c0a1907,1,0x1000000000000000000000000⟩) (includeChild 96 n04403 (noneLeft _)) (by decide +kernel)
theorem n04404 : Solved ⟨9,0x60282422210c0a1907,1,0x0⟩ :=
  overfull 5 (by decide +kernel)
theorem n04387 : Solved ⟨8,0x282422210c0a1907,2,0x1000101160001000000000000⟩ :=
  fork (s:=⟨8,0x282422210c0a1907,2,0x1000101160001000000000000⟩) (includeChild 48 n04388 (includeChild 65 n04389 (includeChild 66 n04395 (includeChild 68 n04400 (includeChild 72 n04401 (includeChild 80 n04402 (includeChild 96 n04404 (noneLeft _)))))))) (by decide +kernel)
theorem n04407 : Solved ⟨10,0x4241302422210c0a1907,0,0x1000101100000000000000000⟩ :=
  identify 117 0xfedcab9873625410 0x6423510 (by decide +kernel)
theorem n04408 : Solved ⟨10,0x4441302422210c0a1907,0,0x1000101000000000000000000⟩ :=
  smaller 0x9875642310 0x6543120 9 (by decide +kernel)
theorem n04409 : Solved ⟨10,0x4841302422210c0a1907,0,0x1000100000000000000000000⟩ :=
  identify 63 0xfedcba9876352410 0x6421530 (by decide +kernel)
theorem n04410 : Solved ⟨10,0x5041302422210c0a1907,0,0x1000000000000000000000000⟩ :=
  identify 249 0xfecbad9832657410 0x6321450 (by decide +kernel)
theorem n04411 : Solved ⟨10,0x6041302422210c0a1907,0,0x0⟩ :=
  overfull 5 (by decide +kernel)
theorem n04406 : Solved ⟨9,0x41302422210c0a1907,1,0x1000101140000000000000000⟩ :=
  fork (s:=⟨9,0x41302422210c0a1907,1,0x1000101140000000000000000⟩) (includeChild 66 n04407 (includeChild 68 n04408 (includeChild 72 n04409 (includeChild 80 n04410 (includeChild 96 n04411 (noneLeft _)))))) (by decide +kernel)
theorem n04413 : Solved ⟨10,0x4442302422210c0a1907,0,0x1000101000000000000000000⟩ :=
  identify 183 0xfedcba8972345610 0x6430512 (by decide +kernel)
theorem n04414 : Solved ⟨10,0x4842302422210c0a1907,0,0x1000100000000000000000000⟩ :=
  identify 119 0xfedcba8976345210 0x6420513 (by decide +kernel)
theorem n04415 : Solved ⟨10,0x5042302422210c0a1907,0,0x1000000000000000000000000⟩ :=
  identify 252 0xfebcad9836247501 0x6230451 (by decide +kernel)
theorem n04416 : Solved ⟨10,0x6042302422210c0a1907,0,0x0⟩ :=
  overfull 5 (by decide +kernel)
theorem n04412 : Solved ⟨9,0x42302422210c0a1907,1,0x1000101100000000000000000⟩ :=
  fork (s:=⟨9,0x42302422210c0a1907,1,0x1000101100000000000000000⟩) (includeChild 68 n04413 (includeChild 72 n04414 (includeChild 80 n04415 (includeChild 96 n04416 (noneLeft _))))) (by decide +kernel)
theorem n04417 : Solved ⟨9,0x44302422210c0a1907,1,0x1000101000000000000000000⟩ :=
  smaller 0x875642310 0x6543120 8 (by decide +kernel)
theorem n04419 : Solved ⟨10,0x5048302422210c0a1907,0,0x1000000000000000000000000⟩ :=
  identify 261 0xfecbad9863524701 0x6210453 (by decide +kernel)
theorem n04420 : Solved ⟨10,0x6048302422210c0a1907,0,0x0⟩ :=
  overfull 5 (by decide +kernel)
theorem n04418 : Solved ⟨9,0x48302422210c0a1907,1,0x1000100000000000000000000⟩ :=
  fork (s:=⟨9,0x48302422210c0a1907,1,0x1000100000000000000000000⟩) (includeChild 80 n04419 (includeChild 96 n04420 (noneLeft _))) (by decide +kernel)
theorem n04422 : Solved ⟨10,0x6050302422210c0a1907,0,0x0⟩ :=
  overfull 5 (by decide +kernel)
theorem n04421 : Solved ⟨9,0x50302422210c0a1907,1,0x1000000000000000000000000⟩ :=
  fork (s:=⟨9,0x50302422210c0a1907,1,0x1000000000000000000000000⟩) (includeChild 96 n04422 (noneLeft _)) (by decide +kernel)
theorem n04423 : Solved ⟨9,0x60302422210c0a1907,1,0x0⟩ :=
  overfull 5 (by decide +kernel)
theorem n04405 : Solved ⟨8,0x302422210c0a1907,2,0x1000101160000000000000000⟩ :=
  fork (s:=⟨8,0x302422210c0a1907,2,0x1000101160000000000000000⟩) (includeChild 65 n04406 (includeChild 66 n04412 (includeChild 68 n04417 (includeChild 72 n04418 (includeChild 80 n04421 (includeChild 96 n04423 (noneLeft _))))))) (by decide +kernel)
theorem n04426 : Solved ⟨10,0x4442412422210c0a1907,0,0x1000101000000000000000000⟩ :=
  identify 687 0xdcbefa6549873210 0x4563210 (by decide +kernel)
theorem n04427 : Solved ⟨10,0x4842412422210c0a1907,0,0x1000100000000000000000000⟩ :=
  identify 192 0xdcbfea8976543210 0x4652130 (by decide +kernel)
theorem n04428 : Solved ⟨10,0x5042412422210c0a1907,0,0x1000000000000000000000000⟩ :=
  identify 630 0xdceafb9654387210 0x4526310 (by decide +kernel)
theorem n04429 : Solved ⟨10,0x6042412422210c0a1907,0,0x0⟩ :=
  identify 689 0xedcfab9873625410 0x4623510 (by decide +kernel)
theorem n04425 : Solved ⟨9,0x42412422210c0a1907,1,0x1000101100000000000000000⟩ :=
  fork (s:=⟨9,0x42412422210c0a1907,1,0x1000101100000000000000000⟩) (includeChild 68 n04426 (includeChild 72 n04427 (includeChild 80 n04428 (includeChild 96 n04429 (noneLeft _))))) (by decide +kernel)
theorem n04430 : Solved ⟨9,0x44412422210c0a1907,1,0x1000101000000000000000000⟩ :=
  smaller 0x875642310 0x6543120 8 (by decide +kernel)
theorem n04432 : Solved ⟨10,0x5048412422210c0a1907,0,0x1000000000000000000000000⟩ :=
  identify 377 0xdcebaf9654328710 0x4521630 (by decide +kernel)
theorem n04433 : Solved ⟨10,0x6048412422210c0a1907,0,0x0⟩ :=
  identify 194 0xedcfba9876352410 0x4621530 (by decide +kernel)
theorem n04431 : Solved ⟨9,0x48412422210c0a1907,1,0x1000100000000000000000000⟩ :=
  fork (s:=⟨9,0x48412422210c0a1907,1,0x1000100000000000000000000⟩) (includeChild 80 n04432 (includeChild 96 n04433 (noneLeft _))) (by decide +kernel)
theorem n04435 : Solved ⟨10,0x6050412422210c0a1907,0,0x0⟩ :=
  identify 641 0xedbafc8362597410 0x4216350 (by decide +kernel)
theorem n04434 : Solved ⟨9,0x50412422210c0a1907,1,0x1000000000000000000000000⟩ :=
  fork (s:=⟨9,0x50412422210c0a1907,1,0x1000000000000000000000000⟩) (includeChild 96 n04435 (noneLeft _)) (by decide +kernel)
theorem n04436 : Solved ⟨9,0x60412422210c0a1907,1,0x0⟩ :=
  fork (s:=⟨9,0x60412422210c0a1907,1,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n04424 : Solved ⟨8,0x412422210c0a1907,2,0x1000101140000000000000000⟩ :=
  fork (s:=⟨8,0x412422210c0a1907,2,0x1000101140000000000000000⟩) (includeChild 66 n04425 (includeChild 68 n04430 (includeChild 72 n04431 (includeChild 80 n04434 (includeChild 96 n04436 (noneLeft _)))))) (by decide +kernel)
theorem n04439 : Solved ⟨10,0x4844422422210c0a1907,0,0x1000100000000000000000000⟩ :=
  identify 688 0xdcbfea8794653210 0x4650213 (by decide +kernel)
theorem n04440 : Solved ⟨10,0x5044422422210c0a1907,0,0x1000000000000000000000000⟩ :=
  identify 873 0xdcefba9456782310 0x4563012 (by decide +kernel)
theorem n04441 : Solved ⟨10,0x6044422422210c0a1907,0,0x0⟩ :=
  identify 928 0xedcfba9782345610 0x4630512 (by decide +kernel)
theorem n04438 : Solved ⟨9,0x44422422210c0a1907,1,0x1000101000000000000000000⟩ :=
  fork (s:=⟨9,0x44422422210c0a1907,1,0x1000101000000000000000000⟩) (includeChild 72 n04439 (includeChild 80 n04440 (includeChild 96 n04441 (noneLeft _)))) (by decide +kernel)
theorem n04443 : Solved ⟨10,0x5048422422210c0a1907,0,0x1000000000000000000000000⟩ :=
  identify 639 0xdcebfa9645378210 0x4526013 (by decide +kernel)
theorem n04444 : Solved ⟨10,0x6048422422210c0a1907,0,0x0⟩ :=
  identify 690 0xedcfba9786345210 0x4620513 (by decide +kernel)
theorem n04442 : Solved ⟨9,0x48422422210c0a1907,1,0x1000100000000000000000000⟩ :=
  fork (s:=⟨9,0x48422422210c0a1907,1,0x1000100000000000000000000⟩) (includeChild 80 n04443 (includeChild 96 n04444 (noneLeft _))) (by decide +kernel)
theorem n04446 : Solved ⟨10,0x6050422422210c0a1907,0,0x0⟩ :=
  identify 876 0xedbfca8369724510 0x4263051 (by decide +kernel)
theorem n04445 : Solved ⟨9,0x50422422210c0a1907,1,0x1000000000000000000000000⟩ :=
  fork (s:=⟨9,0x50422422210c0a1907,1,0x1000000000000000000000000⟩) (includeChild 96 n04446 (noneLeft _)) (by decide +kernel)
theorem n04447 : Solved ⟨9,0x60422422210c0a1907,1,0x0⟩ :=
  fork (s:=⟨9,0x60422422210c0a1907,1,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n04437 : Solved ⟨8,0x422422210c0a1907,2,0x1000101100000000000000000⟩ :=
  fork (s:=⟨8,0x422422210c0a1907,2,0x1000101100000000000000000⟩) (includeChild 68 n04438 (includeChild 72 n04442 (includeChild 80 n04445 (includeChild 96 n04447 (noneLeft _))))) (by decide +kernel)
theorem n04448 : Solved ⟨8,0x442422210c0a1907,2,0x1000101000000000000000000⟩ :=
  smaller 0x75642310 0x6543120 7 (by decide +kernel)
theorem n04451 : Solved ⟨10,0x6050482422210c0a1907,0,0x0⟩ :=
  identify 650 0xedcbfa8635297410 0x4216053 (by decide +kernel)
theorem n04450 : Solved ⟨9,0x50482422210c0a1907,1,0x1000000000000000000000000⟩ :=
  fork (s:=⟨9,0x50482422210c0a1907,1,0x1000000000000000000000000⟩) (includeChild 96 n04451 (noneLeft _)) (by decide +kernel)
theorem n04452 : Solved ⟨9,0x60482422210c0a1907,1,0x0⟩ :=
  fork (s:=⟨9,0x60482422210c0a1907,1,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n04449 : Solved ⟨8,0x482422210c0a1907,2,0x1000100000000000000000000⟩ :=
  fork (s:=⟨8,0x482422210c0a1907,2,0x1000100000000000000000000⟩) (includeChild 80 n04450 (includeChild 96 n04452 (noneLeft _))) (by decide +kernel)
theorem n04454 : Solved ⟨9,0x60502422210c0a1907,1,0x0⟩ :=
  fork (s:=⟨9,0x60502422210c0a1907,1,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n04453 : Solved ⟨8,0x502422210c0a1907,2,0x1000000000000000000000000⟩ :=
  fork (s:=⟨8,0x502422210c0a1907,2,0x1000000000000000000000000⟩) (includeChild 96 n04454 (noneLeft _)) (by decide +kernel)
theorem n04455 : Solved ⟨8,0x602422210c0a1907,2,0x0⟩ :=
  fork (s:=⟨8,0x602422210c0a1907,2,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n04386 : Solved ⟨7,0x2422210c0a1907,3,0x1000101160001010000000000⟩ :=
  fork (s:=⟨7,0x2422210c0a1907,3,0x1000101160001010000000000⟩) (includeChild 40 n04387 (includeChild 48 n04405 (includeChild 65 n04424 (includeChild 66 n04437 (includeChild 68 n04448 (includeChild 72 n04449 (includeChild 80 n04453 (includeChild 96 n04455 (noneLeft _))))))))) (by decide +kernel)
theorem n04459 : Solved ⟨10,0x4241302822210c0a1907,0,0x1000101100000000000000000⟩ :=
  identify 61 0xfebadc9837654201 0x6245310 (by decide +kernel)
theorem n04460 : Solved ⟨10,0x4441302822210c0a1907,0,0x1000101000000000000000000⟩ :=
  identify 342 0xdcfeab7985236410 0x4612530 (by decide +kernel)
theorem n04461 : Solved ⟨10,0x4841302822210c0a1907,0,0x1000100000000000000000000⟩ :=
  overfull 3 (by decide +kernel)
theorem n04462 : Solved ⟨10,0x5041302822210c0a1907,0,0x1000000000000000000000000⟩ :=
  identify 561 0xfecbad9835276401 0x6214530 (by decide +kernel)
theorem n04463 : Solved ⟨10,0x6041302822210c0a1907,0,0x0⟩ :=
  overfull 5 (by decide +kernel)
theorem n04458 : Solved ⟨9,0x41302822210c0a1907,1,0x1000101140000000000000000⟩ :=
  fork (s:=⟨9,0x41302822210c0a1907,1,0x1000101140000000000000000⟩) (includeChild 66 n04459 (includeChild 68 n04460 (includeChild 72 n04461 (includeChild 80 n04462 (includeChild 96 n04463 (noneLeft _)))))) (by decide +kernel)
theorem n04465 : Solved ⟨10,0x4442302822210c0a1907,0,0x1000101000000000000000000⟩ :=
  identify 569 0xfedcab9874365210 0x6402531 (by decide +kernel)
theorem n04466 : Solved ⟨10,0x4842302822210c0a1907,0,0x1000100000000000000000000⟩ :=
  overfull 3 (by decide +kernel)
theorem n04467 : Solved ⟨10,0x5042302822210c0a1907,0,0x1000000000000000000000000⟩ :=
  identify 562 0xfecbad9834765201 0x6204531 (by decide +kernel)
theorem n04468 : Solved ⟨10,0x6042302822210c0a1907,0,0x0⟩ :=
  overfull 5 (by decide +kernel)
theorem n04464 : Solved ⟨9,0x42302822210c0a1907,1,0x1000101100000000000000000⟩ :=
  fork (s:=⟨9,0x42302822210c0a1907,1,0x1000101100000000000000000⟩) (includeChild 68 n04465 (includeChild 72 n04466 (includeChild 80 n04467 (includeChild 96 n04468 (noneLeft _))))) (by decide +kernel)
theorem n04470 : Solved ⟨10,0x4844302822210c0a1907,0,0x1000100000000000000000000⟩ :=
  overfull 3 (by decide +kernel)
theorem n04471 : Solved ⟨10,0x5044302822210c0a1907,0,0x1000000000000000000000000⟩ :=
  identify 601 0xfebadc9852473601 0x6104253 (by decide +kernel)
theorem n04472 : Solved ⟨10,0x6044302822210c0a1907,0,0x0⟩ :=
  overfull 5 (by decide +kernel)
theorem n04469 : Solved ⟨9,0x44302822210c0a1907,1,0x1000101000000000000000000⟩ :=
  fork (s:=⟨9,0x44302822210c0a1907,1,0x1000101000000000000000000⟩) (includeChild 72 n04470 (includeChild 80 n04471 (includeChild 96 n04472 (noneLeft _)))) (by decide +kernel)
theorem n04473 : Solved ⟨9,0x48302822210c0a1907,1,0x1000100000000000000000000⟩ :=
  overfull 3 (by decide +kernel)
theorem n04475 : Solved ⟨10,0x6050302822210c0a1907,0,0x0⟩ :=
  overfull 5 (by decide +kernel)
theorem n04474 : Solved ⟨9,0x50302822210c0a1907,1,0x1000000000000000000000000⟩ :=
  fork (s:=⟨9,0x50302822210c0a1907,1,0x1000000000000000000000000⟩) (includeChild 96 n04475 (noneLeft _)) (by decide +kernel)
theorem n04476 : Solved ⟨9,0x60302822210c0a1907,1,0x0⟩ :=
  overfull 5 (by decide +kernel)
theorem n04457 : Solved ⟨8,0x302822210c0a1907,2,0x1000101160000000000000000⟩ :=
  fork (s:=⟨8,0x302822210c0a1907,2,0x1000101160000000000000000⟩) (includeChild 65 n04458 (includeChild 66 n04464 (includeChild 68 n04469 (includeChild 72 n04473 (includeChild 80 n04474 (includeChild 96 n04476 (noneLeft _))))))) (by decide +kernel)
theorem n04479 : Solved ⟨10,0x4442412822210c0a1907,0,0x1000101000000000000000000⟩ :=
  smaller 0x6549873210 0x5643210 6 (by decide +kernel)
theorem n04480 : Solved ⟨10,0x4842412822210c0a1907,0,0x1000100000000000000000000⟩ :=
  overfull 3 (by decide +kernel)
theorem n04481 : Solved ⟨10,0x5042412822210c0a1907,0,0x1000000000000000000000000⟩ :=
  identify 352 0xbadcef3965487201 0x2456310 (by decide +kernel)
theorem n04482 : Solved ⟨10,0x6042412822210c0a1907,0,0x0⟩ :=
  identify 196 0xedcbaf3987564210 0x4265130 (by decide +kernel)
theorem n04478 : Solved ⟨9,0x42412822210c0a1907,1,0x1000101100000000000000000⟩ :=
  fork (s:=⟨9,0x42412822210c0a1907,1,0x1000101100000000000000000⟩) (includeChild 68 n04479 (includeChild 72 n04480 (includeChild 80 n04481 (includeChild 96 n04482 (noneLeft _))))) (by decide +kernel)
theorem n04484 : Solved ⟨10,0x4844412822210c0a1907,0,0x1000100000000000000000000⟩ :=
  overfull 3 (by decide +kernel)
theorem n04485 : Solved ⟨10,0x5044412822210c0a1907,0,0x1000000000000000000000000⟩ :=
  identify 349 0xdcebaf9564832710 0x4521630 (by decide +kernel)
theorem n04486 : Solved ⟨10,0x6044412822210c0a1907,0,0x0⟩ :=
  identify 202 0xedcfab8975236410 0x4612530 (by decide +kernel)
theorem n04483 : Solved ⟨9,0x44412822210c0a1907,1,0x1000101000000000000000000⟩ :=
  fork (s:=⟨9,0x44412822210c0a1907,1,0x1000101000000000000000000⟩) (includeChild 72 n04484 (includeChild 80 n04485 (includeChild 96 n04486 (noneLeft _)))) (by decide +kernel)
theorem n04487 : Solved ⟨9,0x48412822210c0a1907,1,0x1000100000000000000000000⟩ :=
  overfull 3 (by decide +kernel)
theorem n04489 : Solved ⟨10,0x6050412822210c0a1907,0,0x0⟩ :=
  identify 592 0xedcbaf8352976410 0x4216530 (by decide +kernel)
theorem n04488 : Solved ⟨9,0x50412822210c0a1907,1,0x1000000000000000000000000⟩ :=
  fork (s:=⟨9,0x50412822210c0a1907,1,0x1000000000000000000000000⟩) (includeChild 96 n04489 (noneLeft _)) (by decide +kernel)
theorem n04490 : Solved ⟨9,0x60412822210c0a1907,1,0x0⟩ :=
  fork (s:=⟨9,0x60412822210c0a1907,1,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n04477 : Solved ⟨8,0x412822210c0a1907,2,0x1000101140000000000000000⟩ :=
  fork (s:=⟨8,0x412822210c0a1907,2,0x1000101140000000000000000⟩) (includeChild 66 n04478 (includeChild 68 n04483 (includeChild 72 n04487 (includeChild 80 n04488 (includeChild 96 n04490 (noneLeft _)))))) (by decide +kernel)
theorem n04493 : Solved ⟨10,0x4844422822210c0a1907,0,0x1000100000000000000000000⟩ :=
  overfull 3 (by decide +kernel)
theorem n04494 : Solved ⟨10,0x5044422822210c0a1907,0,0x1000000000000000000000000⟩ :=
  identify 621 0xdcebfa9456837210 0x4526013 (by decide +kernel)
theorem n04495 : Solved ⟨10,0x6044422822210c0a1907,0,0x0⟩ :=
  identify 698 0xedcfba8973456210 0x4620513 (by decide +kernel)
theorem n04492 : Solved ⟨9,0x44422822210c0a1907,1,0x1000101000000000000000000⟩ :=
  fork (s:=⟨9,0x44422822210c0a1907,1,0x1000101000000000000000000⟩) (includeChild 72 n04493 (includeChild 80 n04494 (includeChild 96 n04495 (noneLeft _)))) (by decide +kernel)
theorem n04496 : Solved ⟨9,0x48422822210c0a1907,1,0x1000100000000000000000000⟩ :=
  overfull 3 (by decide +kernel)
theorem n04498 : Solved ⟨10,0x6050422822210c0a1907,0,0x0⟩ :=
  identify 728 0xcbedfa3897465201 0x2460531 (by decide +kernel)
theorem n04497 : Solved ⟨9,0x50422822210c0a1907,1,0x1000000000000000000000000⟩ :=
  fork (s:=⟨9,0x50422822210c0a1907,1,0x1000000000000000000000000⟩) (includeChild 96 n04498 (noneLeft _)) (by decide +kernel)
theorem n04499 : Solved ⟨9,0x60422822210c0a1907,1,0x0⟩ :=
  fork (s:=⟨9,0x60422822210c0a1907,1,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n04491 : Solved ⟨8,0x422822210c0a1907,2,0x1000101100000000000000000⟩ :=
  fork (s:=⟨8,0x422822210c0a1907,2,0x1000101100000000000000000⟩) (includeChild 68 n04492 (includeChild 72 n04496 (includeChild 80 n04497 (includeChild 96 n04499 (noneLeft _))))) (by decide +kernel)
theorem n04501 : Solved ⟨9,0x48442822210c0a1907,1,0x1000100000000000000000000⟩ :=
  overfull 3 (by decide +kernel)
theorem n04503 : Solved ⟨10,0x6050442822210c0a1907,0,0x0⟩ :=
  identify 652 0xedbcfa8527394610 0x4126053 (by decide +kernel)
theorem n04502 : Solved ⟨9,0x50442822210c0a1907,1,0x1000000000000000000000000⟩ :=
  fork (s:=⟨9,0x50442822210c0a1907,1,0x1000000000000000000000000⟩) (includeChild 96 n04503 (noneLeft _)) (by decide +kernel)
theorem n04504 : Solved ⟨9,0x60442822210c0a1907,1,0x0⟩ :=
  fork (s:=⟨9,0x60442822210c0a1907,1,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n04500 : Solved ⟨8,0x442822210c0a1907,2,0x1000101000000000000000000⟩ :=
  fork (s:=⟨8,0x442822210c0a1907,2,0x1000101000000000000000000⟩) (includeChild 72 n04501 (includeChild 80 n04502 (includeChild 96 n04504 (noneLeft _)))) (by decide +kernel)
theorem n04505 : Solved ⟨8,0x482822210c0a1907,2,0x1000100000000000000000000⟩ :=
  overfull 3 (by decide +kernel)
theorem n04507 : Solved ⟨9,0x60502822210c0a1907,1,0x0⟩ :=
  fork (s:=⟨9,0x60502822210c0a1907,1,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n04506 : Solved ⟨8,0x502822210c0a1907,2,0x1000000000000000000000000⟩ :=
  fork (s:=⟨8,0x502822210c0a1907,2,0x1000000000000000000000000⟩) (includeChild 96 n04507 (noneLeft _)) (by decide +kernel)
theorem n04508 : Solved ⟨8,0x602822210c0a1907,2,0x0⟩ :=
  fork (s:=⟨8,0x602822210c0a1907,2,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n04456 : Solved ⟨7,0x2822210c0a1907,3,0x1000101160001000000000000⟩ :=
  fork (s:=⟨7,0x2822210c0a1907,3,0x1000101160001000000000000⟩) (includeChild 48 n04457 (includeChild 65 n04477 (includeChild 66 n04491 (includeChild 68 n04500 (includeChild 72 n04505 (includeChild 80 n04506 (includeChild 96 n04508 (noneLeft _)))))))) (by decide +kernel)
theorem n04512 : Solved ⟨10,0x4442413022210c0a1907,0,0x1000101000000000000000000⟩ :=
  smaller 0x6549873210 0x5643210 6 (by decide +kernel)
theorem n04513 : Solved ⟨10,0x4842413022210c0a1907,0,0x1000100000000000000000000⟩ :=
  smaller 0x6549873210 0x5643210 6 (by decide +kernel)
theorem n04514 : Solved ⟨10,0x5042413022210c0a1907,0,0x1000000000000000000000000⟩ :=
  identify 345 0xbaefdc3654987201 0x2564310 (by decide +kernel)
theorem n04515 : Solved ⟨10,0x6042413022210c0a1907,0,0x0⟩ :=
  identify 588 0xbaedfc3698725401 0x2463510 (by decide +kernel)
theorem n04511 : Solved ⟨9,0x42413022210c0a1907,1,0x1000101100000000000000000⟩ :=
  fork (s:=⟨9,0x42413022210c0a1907,1,0x1000101100000000000000000⟩) (includeChild 68 n04512 (includeChild 72 n04513 (includeChild 80 n04514 (includeChild 96 n04515 (noneLeft _))))) (by decide +kernel)
theorem n04517 : Solved ⟨10,0x4844413022210c0a1907,0,0x1000100000000000000000000⟩ :=
  smaller 0x6549872310 0x5643120 6 (by decide +kernel)
theorem n04518 : Solved ⟨10,0x5044413022210c0a1907,0,0x1000000000000000000000000⟩ :=
  identify 283 0xefcbad5648973210 0x5632140 (by decide +kernel)
theorem n04519 : Solved ⟨10,0x6044413022210c0a1907,0,0x0⟩ :=
  identify 438 0xedfabc6897253410 0x4612350 (by decide +kernel)
theorem n04516 : Solved ⟨9,0x44413022210c0a1907,1,0x1000101000000000000000000⟩ :=
  fork (s:=⟨9,0x44413022210c0a1907,1,0x1000101000000000000000000⟩) (includeChild 72 n04517 (includeChild 80 n04518 (includeChild 96 n04519 (noneLeft _)))) (by decide +kernel)
theorem n04521 : Solved ⟨10,0x5048413022210c0a1907,0,0x1000000000000000000000000⟩ :=
  identify 434 0xcbfeda3987654201 0x2654130 (by decide +kernel)
theorem n04522 : Solved ⟨10,0x6048413022210c0a1907,0,0x0⟩ :=
  identify 358 0xedcbfa6398752410 0x4261530 (by decide +kernel)
theorem n04520 : Solved ⟨9,0x48413022210c0a1907,1,0x1000100000000000000000000⟩ :=
  fork (s:=⟨9,0x48413022210c0a1907,1,0x1000100000000000000000000⟩) (includeChild 80 n04521 (includeChild 96 n04522 (noneLeft _))) (by decide +kernel)
theorem n04524 : Solved ⟨10,0x6050413022210c0a1907,0,0x0⟩ :=
  identify 632 0xcbfeda3897625401 0x2643150 (by decide +kernel)
theorem n04523 : Solved ⟨9,0x50413022210c0a1907,1,0x1000000000000000000000000⟩ :=
  fork (s:=⟨9,0x50413022210c0a1907,1,0x1000000000000000000000000⟩) (includeChild 96 n04524 (noneLeft _)) (by decide +kernel)
theorem n04525 : Solved ⟨9,0x60413022210c0a1907,1,0x0⟩ :=
  fork (s:=⟨9,0x60413022210c0a1907,1,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n04510 : Solved ⟨8,0x413022210c0a1907,2,0x1000101140000000000000000⟩ :=
  fork (s:=⟨8,0x413022210c0a1907,2,0x1000101140000000000000000⟩) (includeChild 66 n04511 (includeChild 68 n04516 (includeChild 72 n04520 (includeChild 80 n04523 (includeChild 96 n04525 (noneLeft _)))))) (by decide +kernel)
theorem n04528 : Solved ⟨10,0x4844423022210c0a1907,0,0x1000100000000000000000000⟩ :=
  identify 631 0xdcfbea6879345210 0x4625013 (by decide +kernel)
theorem n04529 : Solved ⟨10,0x5044423022210c0a1907,0,0x1000000000000000000000000⟩ :=
  identify 286 0xefcbad4658973210 0x5632041 (by decide +kernel)
theorem n04530 : Solved ⟨10,0x6044423022210c0a1907,0,0x0⟩ :=
  identify 819 0xedfbca6879324510 0x4623015 (by decide +kernel)
theorem n04527 : Solved ⟨9,0x44423022210c0a1907,1,0x1000101000000000000000000⟩ :=
  fork (s:=⟨9,0x44423022210c0a1907,1,0x1000101000000000000000000⟩) (includeChild 72 n04528 (includeChild 80 n04529 (includeChild 96 n04530 (noneLeft _)))) (by decide +kernel)
theorem n04532 : Solved ⟨10,0x5048423022210c0a1907,0,0x1000000000000000000000000⟩ :=
  identify 435 0xcbfeda3987645201 0x2654031 (by decide +kernel)
theorem n04533 : Solved ⟨10,0x6048423022210c0a1907,0,0x0⟩ :=
  identify 717 0xcbedfa3698745201 0x2460531 (by decide +kernel)
theorem n04531 : Solved ⟨9,0x48423022210c0a1907,1,0x1000100000000000000000000⟩ :=
  fork (s:=⟨9,0x48423022210c0a1907,1,0x1000100000000000000000000⟩) (includeChild 80 n04532 (includeChild 96 n04533 (noneLeft _))) (by decide +kernel)
theorem n04535 : Solved ⟨10,0x6050423022210c0a1907,0,0x0⟩ :=
  identify 637 0xcbfeda3897624501 0x2643051 (by decide +kernel)
theorem n04534 : Solved ⟨9,0x50423022210c0a1907,1,0x1000000000000000000000000⟩ :=
  fork (s:=⟨9,0x50423022210c0a1907,1,0x1000000000000000000000000⟩) (includeChild 96 n04535 (noneLeft _)) (by decide +kernel)
theorem n04536 : Solved ⟨9,0x60423022210c0a1907,1,0x0⟩ :=
  fork (s:=⟨9,0x60423022210c0a1907,1,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n04526 : Solved ⟨8,0x423022210c0a1907,2,0x1000101100000000000000000⟩ :=
  fork (s:=⟨8,0x423022210c0a1907,2,0x1000101100000000000000000⟩) (includeChild 68 n04527 (includeChild 72 n04531 (includeChild 80 n04534 (includeChild 96 n04536 (noneLeft _))))) (by decide +kernel)
theorem n04539 : Solved ⟨10,0x5048443022210c0a1907,0,0x1000000000000000000000000⟩ :=
  identify 311 0xfebacd7985462301 0x6510243 (by decide +kernel)
theorem n04540 : Solved ⟨10,0x6048443022210c0a1907,0,0x0⟩ :=
  identify 441 0xedfbca6798523410 0x4612053 (by decide +kernel)
theorem n04538 : Solved ⟨9,0x48443022210c0a1907,1,0x1000100000000000000000000⟩ :=
  fork (s:=⟨9,0x48443022210c0a1907,1,0x1000100000000000000000000⟩) (includeChild 80 n04539 (includeChild 96 n04540 (noneLeft _))) (by decide +kernel)
theorem n04542 : Solved ⟨10,0x6050443022210c0a1907,0,0x0⟩ :=
  identify 325 0xfbdaec8792534601 0x6130425 (by decide +kernel)
theorem n04541 : Solved ⟨9,0x50443022210c0a1907,1,0x1000000000000000000000000⟩ :=
  fork (s:=⟨9,0x50443022210c0a1907,1,0x1000000000000000000000000⟩) (includeChild 96 n04542 (noneLeft _)) (by decide +kernel)
theorem n04543 : Solved ⟨9,0x60443022210c0a1907,1,0x0⟩ :=
  fork (s:=⟨9,0x60443022210c0a1907,1,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n04537 : Solved ⟨8,0x443022210c0a1907,2,0x1000101000000000000000000⟩ :=
  fork (s:=⟨8,0x443022210c0a1907,2,0x1000101000000000000000000⟩) (includeChild 72 n04538 (includeChild 80 n04541 (includeChild 96 n04543 (noneLeft _)))) (by decide +kernel)
theorem n04546 : Solved ⟨10,0x6050483022210c0a1907,0,0x0⟩ :=
  identify 817 0xdcfeba3897652401 0x2641053 (by decide +kernel)
theorem n04545 : Solved ⟨9,0x50483022210c0a1907,1,0x1000000000000000000000000⟩ :=
  fork (s:=⟨9,0x50483022210c0a1907,1,0x1000000000000000000000000⟩) (includeChild 96 n04546 (noneLeft _)) (by decide +kernel)
theorem n04547 : Solved ⟨9,0x60483022210c0a1907,1,0x0⟩ :=
  fork (s:=⟨9,0x60483022210c0a1907,1,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n04544 : Solved ⟨8,0x483022210c0a1907,2,0x1000100000000000000000000⟩ :=
  fork (s:=⟨8,0x483022210c0a1907,2,0x1000100000000000000000000⟩) (includeChild 80 n04545 (includeChild 96 n04547 (noneLeft _))) (by decide +kernel)
theorem n04549 : Solved ⟨9,0x60503022210c0a1907,1,0x0⟩ :=
  fork (s:=⟨9,0x60503022210c0a1907,1,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n04548 : Solved ⟨8,0x503022210c0a1907,2,0x1000000000000000000000000⟩ :=
  fork (s:=⟨8,0x503022210c0a1907,2,0x1000000000000000000000000⟩) (includeChild 96 n04549 (noneLeft _)) (by decide +kernel)
theorem n04550 : Solved ⟨8,0x603022210c0a1907,2,0x0⟩ :=
  fork (s:=⟨8,0x603022210c0a1907,2,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n04509 : Solved ⟨7,0x3022210c0a1907,3,0x1000101160000000000000000⟩ :=
  fork (s:=⟨7,0x3022210c0a1907,3,0x1000101160000000000000000⟩) (includeChild 65 n04510 (includeChild 66 n04526 (includeChild 68 n04537 (includeChild 72 n04544 (includeChild 80 n04548 (includeChild 96 n04550 (noneLeft _))))))) (by decide +kernel)
theorem n04553 : Solved ⟨9,0x44424122210c0a1907,1,0x1000101000000000000000000⟩ :=
  smaller 0x548763210 0x5643210 6 (by decide +kernel)
theorem n04554 : Solved ⟨9,0x48424122210c0a1907,1,0x1000100000000000000000000⟩ :=
  smaller 0x548763210 0x5643210 6 (by decide +kernel)
theorem n04555 : Solved ⟨9,0x50424122210c0a1907,1,0x1000000000000000000000000⟩ :=
  smaller 0x548763210 0x5643210 6 (by decide +kernel)
theorem n04556 : Solved ⟨9,0x60424122210c0a1907,1,0x0⟩ :=
  fork (s:=⟨9,0x60424122210c0a1907,1,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n04552 : Solved ⟨8,0x424122210c0a1907,2,0x1000101100000000000000000⟩ :=
  fork (s:=⟨8,0x424122210c0a1907,2,0x1000101100000000000000000⟩) (includeChild 68 n04553 (includeChild 72 n04554 (includeChild 80 n04555 (includeChild 96 n04556 (noneLeft _))))) (by decide +kernel)
theorem n04558 : Solved ⟨9,0x48444122210c0a1907,1,0x1000100000000000000000000⟩ :=
  smaller 0x548762310 0x5643120 6 (by decide +kernel)
theorem n04559 : Solved ⟨9,0x50444122210c0a1907,1,0x1000000000000000000000000⟩ :=
  smaller 0x548762310 0x5643120 6 (by decide +kernel)
theorem n04560 : Solved ⟨9,0x60444122210c0a1907,1,0x0⟩ :=
  fork (s:=⟨9,0x60444122210c0a1907,1,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n04557 : Solved ⟨8,0x444122210c0a1907,2,0x1000101000000000000000000⟩ :=
  fork (s:=⟨8,0x444122210c0a1907,2,0x1000101000000000000000000⟩) (includeChild 72 n04558 (includeChild 80 n04559 (includeChild 96 n04560 (noneLeft _)))) (by decide +kernel)
theorem n04563 : Solved ⟨10,0x6050484122210c0a1907,0,0x0⟩ :=
  identify 361 0xedcbfa8359427610 0x4251630 (by decide +kernel)
theorem n04562 : Solved ⟨9,0x50484122210c0a1907,1,0x1000000000000000000000000⟩ :=
  fork (s:=⟨9,0x50484122210c0a1907,1,0x1000000000000000000000000⟩) (includeChild 96 n04563 (noneLeft _)) (by decide +kernel)
theorem n04564 : Solved ⟨9,0x60484122210c0a1907,1,0x0⟩ :=
  fork (s:=⟨9,0x60484122210c0a1907,1,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n04561 : Solved ⟨8,0x484122210c0a1907,2,0x1000100000000000000000000⟩ :=
  fork (s:=⟨8,0x484122210c0a1907,2,0x1000100000000000000000000⟩) (includeChild 80 n04562 (includeChild 96 n04564 (noneLeft _))) (by decide +kernel)
theorem n04566 : Solved ⟨9,0x60504122210c0a1907,1,0x0⟩ :=
  fork (s:=⟨9,0x60504122210c0a1907,1,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n04565 : Solved ⟨8,0x504122210c0a1907,2,0x1000000000000000000000000⟩ :=
  fork (s:=⟨8,0x504122210c0a1907,2,0x1000000000000000000000000⟩) (includeChild 96 n04566 (noneLeft _)) (by decide +kernel)
theorem n04567 : Solved ⟨8,0x604122210c0a1907,2,0x0⟩ :=
  fork (s:=⟨8,0x604122210c0a1907,2,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n04551 : Solved ⟨7,0x4122210c0a1907,3,0x1000101140000000000000000⟩ :=
  fork (s:=⟨7,0x4122210c0a1907,3,0x1000101140000000000000000⟩) (includeChild 66 n04552 (includeChild 68 n04557 (includeChild 72 n04561 (includeChild 80 n04565 (includeChild 96 n04567 (noneLeft _)))))) (by decide +kernel)
theorem n04571 : Solved ⟨10,0x5048444222210c0a1907,0,0x1000000000000000000000000⟩ :=
  identify 549 0xfedcba4597386210 0x5420631 (by decide +kernel)
theorem n04572 : Solved ⟨10,0x6048444222210c0a1907,0,0x0⟩ :=
  identify 692 0xedcfba4957368210 0x4520613 (by decide +kernel)
theorem n04570 : Solved ⟨9,0x48444222210c0a1907,1,0x1000100000000000000000000⟩ :=
  fork (s:=⟨9,0x48444222210c0a1907,1,0x1000100000000000000000000⟩) (includeChild 80 n04571 (includeChild 96 n04572 (noneLeft _))) (by decide +kernel)
theorem n04574 : Solved ⟨10,0x6050444222210c0a1907,0,0x0⟩ :=
  identify 813 0xedfbca8459372610 0x4523016 (by decide +kernel)
theorem n04573 : Solved ⟨9,0x50444222210c0a1907,1,0x1000000000000000000000000⟩ :=
  fork (s:=⟨9,0x50444222210c0a1907,1,0x1000000000000000000000000⟩) (includeChild 96 n04574 (noneLeft _)) (by decide +kernel)
theorem n04575 : Solved ⟨9,0x60444222210c0a1907,1,0x0⟩ :=
  fork (s:=⟨9,0x60444222210c0a1907,1,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n04569 : Solved ⟨8,0x444222210c0a1907,2,0x1000101000000000000000000⟩ :=
  fork (s:=⟨8,0x444222210c0a1907,2,0x1000101000000000000000000⟩) (includeChild 72 n04570 (includeChild 80 n04573 (includeChild 96 n04575 (noneLeft _)))) (by decide +kernel)
theorem n04578 : Solved ⟨10,0x6050484222210c0a1907,0,0x0⟩ :=
  identify 718 0xcbedfa3849576201 0x2450631 (by decide +kernel)
theorem n04577 : Solved ⟨9,0x50484222210c0a1907,1,0x1000000000000000000000000⟩ :=
  fork (s:=⟨9,0x50484222210c0a1907,1,0x1000000000000000000000000⟩) (includeChild 96 n04578 (noneLeft _)) (by decide +kernel)
theorem n04579 : Solved ⟨9,0x60484222210c0a1907,1,0x0⟩ :=
  fork (s:=⟨9,0x60484222210c0a1907,1,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n04576 : Solved ⟨8,0x484222210c0a1907,2,0x1000100000000000000000000⟩ :=
  fork (s:=⟨8,0x484222210c0a1907,2,0x1000100000000000000000000⟩) (includeChild 80 n04577 (includeChild 96 n04579 (noneLeft _))) (by decide +kernel)
theorem n04581 : Solved ⟨9,0x60504222210c0a1907,1,0x0⟩ :=
  fork (s:=⟨9,0x60504222210c0a1907,1,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n04580 : Solved ⟨8,0x504222210c0a1907,2,0x1000000000000000000000000⟩ :=
  fork (s:=⟨8,0x504222210c0a1907,2,0x1000000000000000000000000⟩) (includeChild 96 n04581 (noneLeft _)) (by decide +kernel)
theorem n04582 : Solved ⟨8,0x604222210c0a1907,2,0x0⟩ :=
  fork (s:=⟨8,0x604222210c0a1907,2,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n04568 : Solved ⟨7,0x4222210c0a1907,3,0x1000101100000000000000000⟩ :=
  fork (s:=⟨7,0x4222210c0a1907,3,0x1000101100000000000000000⟩) (includeChild 68 n04569 (includeChild 72 n04576 (includeChild 80 n04580 (includeChild 96 n04582 (noneLeft _))))) (by decide +kernel)
theorem n04586 : Solved ⟨10,0x6050484422210c0a1907,0,0x0⟩ :=
  identify 447 0xedfcba8549632710 0x4521063 (by decide +kernel)
theorem n04585 : Solved ⟨9,0x50484422210c0a1907,1,0x1000000000000000000000000⟩ :=
  fork (s:=⟨9,0x50484422210c0a1907,1,0x1000000000000000000000000⟩) (includeChild 96 n04586 (noneLeft _)) (by decide +kernel)
theorem n04587 : Solved ⟨9,0x60484422210c0a1907,1,0x0⟩ :=
  fork (s:=⟨9,0x60484422210c0a1907,1,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n04584 : Solved ⟨8,0x484422210c0a1907,2,0x1000100000000000000000000⟩ :=
  fork (s:=⟨8,0x484422210c0a1907,2,0x1000100000000000000000000⟩) (includeChild 80 n04585 (includeChild 96 n04587 (noneLeft _))) (by decide +kernel)
theorem n04589 : Solved ⟨9,0x60504422210c0a1907,1,0x0⟩ :=
  fork (s:=⟨9,0x60504422210c0a1907,1,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n04588 : Solved ⟨8,0x504422210c0a1907,2,0x1000000000000000000000000⟩ :=
  fork (s:=⟨8,0x504422210c0a1907,2,0x1000000000000000000000000⟩) (includeChild 96 n04589 (noneLeft _)) (by decide +kernel)
theorem n04590 : Solved ⟨8,0x604422210c0a1907,2,0x0⟩ :=
  fork (s:=⟨8,0x604422210c0a1907,2,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n04583 : Solved ⟨7,0x4422210c0a1907,3,0x1000101000000000000000000⟩ :=
  fork (s:=⟨7,0x4422210c0a1907,3,0x1000101000000000000000000⟩) (includeChild 72 n04584 (includeChild 80 n04588 (includeChild 96 n04590 (noneLeft _)))) (by decide +kernel)
theorem n04593 : Solved ⟨9,0x60504822210c0a1907,1,0x0⟩ :=
  fork (s:=⟨9,0x60504822210c0a1907,1,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n04592 : Solved ⟨8,0x504822210c0a1907,2,0x1000000000000000000000000⟩ :=
  fork (s:=⟨8,0x504822210c0a1907,2,0x1000000000000000000000000⟩) (includeChild 96 n04593 (noneLeft _)) (by decide +kernel)
theorem n04594 : Solved ⟨8,0x604822210c0a1907,2,0x0⟩ :=
  fork (s:=⟨8,0x604822210c0a1907,2,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n04591 : Solved ⟨7,0x4822210c0a1907,3,0x1000100000000000000000000⟩ :=
  fork (s:=⟨7,0x4822210c0a1907,3,0x1000100000000000000000000⟩) (includeChild 80 n04592 (includeChild 96 n04594 (noneLeft _))) (by decide +kernel)
theorem n04596 : Solved ⟨8,0x605022210c0a1907,2,0x0⟩ :=
  fork (s:=⟨8,0x605022210c0a1907,2,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n04595 : Solved ⟨7,0x5022210c0a1907,3,0x1000000000000000000000000⟩ :=
  fork (s:=⟨7,0x5022210c0a1907,3,0x1000000000000000000000000⟩) (includeChild 96 n04596 (noneLeft _)) (by decide +kernel)
theorem n04597 : Solved ⟨7,0x6022210c0a1907,3,0x0⟩ :=
  fork (s:=⟨7,0x6022210c0a1907,3,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n04385 : Solved ⟨6,0x22210c0a1907,4,0x1000101160001011000000000⟩ :=
  fork (s:=⟨6,0x22210c0a1907,4,0x1000101160001011000000000⟩) (includeChild 36 n04386 (includeChild 40 n04456 (includeChild 48 n04509 (includeChild 65 n04551 (includeChild 66 n04568 (includeChild 68 n04583 (includeChild 72 n04591 (includeChild 80 n04595 (includeChild 96 n04597 (noneLeft _)))))))))) (by decide +kernel)
theorem n04598 : Solved ⟨6,0x24210c0a1907,4,0x1000101160001010000000000⟩ :=
  smaller 0x542310 0x6543120 5 (by decide +kernel)
theorem n04602 : Solved ⟨9,0x42413028210c0a1907,1,0x1000101100000000000000000⟩ :=
  smaller 0x654873210 0x5643210 5 (by decide +kernel)
theorem n04603 : Solved ⟨9,0x44413028210c0a1907,1,0x1000101000000000000000000⟩ :=
  smaller 0x654873210 0x5643210 5 (by decide +kernel)
theorem n04604 : Solved ⟨9,0x48413028210c0a1907,1,0x1000100000000000000000000⟩ :=
  overfull 3 (by decide +kernel)
theorem n04606 : Solved ⟨10,0x6050413028210c0a1907,0,0x0⟩ :=
  identify 979 0xdcbafe3289765401 0x2164530 (by decide +kernel)
theorem n04605 : Solved ⟨9,0x50413028210c0a1907,1,0x1000000000000000000000000⟩ :=
  fork (s:=⟨9,0x50413028210c0a1907,1,0x1000000000000000000000000⟩) (includeChild 96 n04606 (noneLeft _)) (by decide +kernel)
theorem n04607 : Solved ⟨9,0x60413028210c0a1907,1,0x0⟩ :=
  fork (s:=⟨9,0x60413028210c0a1907,1,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n04601 : Solved ⟨8,0x413028210c0a1907,2,0x1000101140000000000000000⟩ :=
  fork (s:=⟨8,0x413028210c0a1907,2,0x1000101140000000000000000⟩) (includeChild 66 n04602 (includeChild 68 n04603 (includeChild 72 n04604 (includeChild 80 n04605 (includeChild 96 n04607 (noneLeft _)))))) (by decide +kernel)
theorem n04610 : Solved ⟨10,0x4844423028210c0a1907,0,0x1000100000000000000000000⟩ :=
  overfull 3 (by decide +kernel)
theorem n04611 : Solved ⟨10,0x5044423028210c0a1907,0,0x1000000000000000000000000⟩ :=
  identify 310 0xefcbad4658793201 0x5621043 (by decide +kernel)
theorem n04612 : Solved ⟨10,0x6044423028210c0a1907,0,0x0⟩ :=
  identify 476 0xedfcba6879324510 0x4621053 (by decide +kernel)
theorem n04609 : Solved ⟨9,0x44423028210c0a1907,1,0x1000101000000000000000000⟩ :=
  fork (s:=⟨9,0x44423028210c0a1907,1,0x1000101000000000000000000⟩) (includeChild 72 n04610 (includeChild 80 n04611 (includeChild 96 n04612 (noneLeft _)))) (by decide +kernel)
theorem n04613 : Solved ⟨9,0x48423028210c0a1907,1,0x1000100000000000000000000⟩ :=
  overfull 3 (by decide +kernel)
theorem n04615 : Solved ⟨10,0x6050423028210c0a1907,0,0x0⟩ :=
  identify 823 0xdcfeab3879642501 0x2640153 (by decide +kernel)
theorem n04614 : Solved ⟨9,0x50423028210c0a1907,1,0x1000000000000000000000000⟩ :=
  fork (s:=⟨9,0x50423028210c0a1907,1,0x1000000000000000000000000⟩) (includeChild 96 n04615 (noneLeft _)) (by decide +kernel)
theorem n04616 : Solved ⟨9,0x60423028210c0a1907,1,0x0⟩ :=
  fork (s:=⟨9,0x60423028210c0a1907,1,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n04608 : Solved ⟨8,0x423028210c0a1907,2,0x1000101100000000000000000⟩ :=
  fork (s:=⟨8,0x423028210c0a1907,2,0x1000101100000000000000000⟩) (includeChild 68 n04609 (includeChild 72 n04613 (includeChild 80 n04614 (includeChild 96 n04616 (noneLeft _))))) (by decide +kernel)
theorem n04617 : Solved ⟨8,0x443028210c0a1907,2,0x1000101000000000000000000⟩ :=
  smaller 0x76542310 0x6543120 7 (by decide +kernel)
theorem n04618 : Solved ⟨8,0x483028210c0a1907,2,0x1000100000000000000000000⟩ :=
  overfull 3 (by decide +kernel)
theorem n04620 : Solved ⟨9,0x60503028210c0a1907,1,0x0⟩ :=
  fork (s:=⟨9,0x60503028210c0a1907,1,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n04619 : Solved ⟨8,0x503028210c0a1907,2,0x1000000000000000000000000⟩ :=
  fork (s:=⟨8,0x503028210c0a1907,2,0x1000000000000000000000000⟩) (includeChild 96 n04620 (noneLeft _)) (by decide +kernel)
theorem n04621 : Solved ⟨8,0x603028210c0a1907,2,0x0⟩ :=
  fork (s:=⟨8,0x603028210c0a1907,2,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n04600 : Solved ⟨7,0x3028210c0a1907,3,0x1000101160000000000000000⟩ :=
  fork (s:=⟨7,0x3028210c0a1907,3,0x1000101160000000000000000⟩) (includeChild 65 n04601 (includeChild 66 n04608 (includeChild 68 n04617 (includeChild 72 n04618 (includeChild 80 n04619 (includeChild 96 n04621 (noneLeft _))))))) (by decide +kernel)
theorem n04623 : Solved ⟨8,0x424128210c0a1907,2,0x1000101100000000000000000⟩ :=
  smaller 0x54763210 0x5643210 5 (by decide +kernel)
theorem n04624 : Solved ⟨8,0x444128210c0a1907,2,0x1000101000000000000000000⟩ :=
  smaller 0x54763210 0x5643210 5 (by decide +kernel)
theorem n04625 : Solved ⟨8,0x484128210c0a1907,2,0x1000100000000000000000000⟩ :=
  overfull 3 (by decide +kernel)
theorem n04627 : Solved ⟨9,0x60504128210c0a1907,1,0x0⟩ :=
  fork (s:=⟨9,0x60504128210c0a1907,1,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n04626 : Solved ⟨8,0x504128210c0a1907,2,0x1000000000000000000000000⟩ :=
  fork (s:=⟨8,0x504128210c0a1907,2,0x1000000000000000000000000⟩) (includeChild 96 n04627 (noneLeft _)) (by decide +kernel)
theorem n04628 : Solved ⟨8,0x604128210c0a1907,2,0x0⟩ :=
  fork (s:=⟨8,0x604128210c0a1907,2,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n04622 : Solved ⟨7,0x4128210c0a1907,3,0x1000101140000000000000000⟩ :=
  fork (s:=⟨7,0x4128210c0a1907,3,0x1000101140000000000000000⟩) (includeChild 66 n04623 (includeChild 68 n04624 (includeChild 72 n04625 (includeChild 80 n04626 (includeChild 96 n04628 (noneLeft _)))))) (by decide +kernel)
theorem n04631 : Solved ⟨9,0x48444228210c0a1907,1,0x1000100000000000000000000⟩ :=
  overfull 3 (by decide +kernel)
theorem n04633 : Solved ⟨10,0x6050444228210c0a1907,0,0x0⟩ :=
  identify 430 0xedfcba8495736210 0x4521063 (by decide +kernel)
theorem n04632 : Solved ⟨9,0x50444228210c0a1907,1,0x1000000000000000000000000⟩ :=
  fork (s:=⟨9,0x50444228210c0a1907,1,0x1000000000000000000000000⟩) (includeChild 96 n04633 (noneLeft _)) (by decide +kernel)
theorem n04634 : Solved ⟨9,0x60444228210c0a1907,1,0x0⟩ :=
  fork (s:=⟨9,0x60444228210c0a1907,1,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n04630 : Solved ⟨8,0x444228210c0a1907,2,0x1000101000000000000000000⟩ :=
  fork (s:=⟨8,0x444228210c0a1907,2,0x1000101000000000000000000⟩) (includeChild 72 n04631 (includeChild 80 n04632 (includeChild 96 n04634 (noneLeft _)))) (by decide +kernel)
theorem n04635 : Solved ⟨8,0x484228210c0a1907,2,0x1000100000000000000000000⟩ :=
  overfull 3 (by decide +kernel)
theorem n04637 : Solved ⟨9,0x60504228210c0a1907,1,0x0⟩ :=
  fork (s:=⟨9,0x60504228210c0a1907,1,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n04636 : Solved ⟨8,0x504228210c0a1907,2,0x1000000000000000000000000⟩ :=
  fork (s:=⟨8,0x504228210c0a1907,2,0x1000000000000000000000000⟩) (includeChild 96 n04637 (noneLeft _)) (by decide +kernel)
theorem n04638 : Solved ⟨8,0x604228210c0a1907,2,0x0⟩ :=
  fork (s:=⟨8,0x604228210c0a1907,2,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n04629 : Solved ⟨7,0x4228210c0a1907,3,0x1000101100000000000000000⟩ :=
  fork (s:=⟨7,0x4228210c0a1907,3,0x1000101100000000000000000⟩) (includeChild 68 n04630 (includeChild 72 n04635 (includeChild 80 n04636 (includeChild 96 n04638 (noneLeft _))))) (by decide +kernel)
theorem n04639 : Solved ⟨7,0x4428210c0a1907,3,0x1000101000000000000000000⟩ :=
  smaller 0x6542310 0x6543120 6 (by decide +kernel)
theorem n04640 : Solved ⟨7,0x4828210c0a1907,3,0x1000100000000000000000000⟩ :=
  overfull 3 (by decide +kernel)
theorem n04642 : Solved ⟨8,0x605028210c0a1907,2,0x0⟩ :=
  fork (s:=⟨8,0x605028210c0a1907,2,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n04641 : Solved ⟨7,0x5028210c0a1907,3,0x1000000000000000000000000⟩ :=
  fork (s:=⟨7,0x5028210c0a1907,3,0x1000000000000000000000000⟩) (includeChild 96 n04642 (noneLeft _)) (by decide +kernel)
theorem n04643 : Solved ⟨7,0x6028210c0a1907,3,0x0⟩ :=
  fork (s:=⟨7,0x6028210c0a1907,3,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n04599 : Solved ⟨6,0x28210c0a1907,4,0x1000101160001000000000000⟩ :=
  fork (s:=⟨6,0x28210c0a1907,4,0x1000101160001000000000000⟩) (includeChild 48 n04600 (includeChild 65 n04622 (includeChild 66 n04629 (includeChild 68 n04639 (includeChild 72 n04640 (includeChild 80 n04641 (includeChild 96 n04643 (noneLeft _)))))))) (by decide +kernel)
theorem n04646 : Solved ⟨8,0x424130210c0a1907,2,0x1000101100000000000000000⟩ :=
  smaller 0x54763210 0x5643210 5 (by decide +kernel)
theorem n04647 : Solved ⟨8,0x444130210c0a1907,2,0x1000101000000000000000000⟩ :=
  smaller 0x54763210 0x5643210 5 (by decide +kernel)
theorem n04648 : Solved ⟨8,0x484130210c0a1907,2,0x1000100000000000000000000⟩ :=
  smaller 0x54763210 0x5643210 5 (by decide +kernel)
theorem n04650 : Solved ⟨9,0x60504130210c0a1907,1,0x0⟩ :=
  fork (s:=⟨9,0x60504130210c0a1907,1,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n04649 : Solved ⟨8,0x504130210c0a1907,2,0x1000000000000000000000000⟩ :=
  fork (s:=⟨8,0x504130210c0a1907,2,0x1000000000000000000000000⟩) (includeChild 96 n04650 (noneLeft _)) (by decide +kernel)
theorem n04651 : Solved ⟨8,0x604130210c0a1907,2,0x0⟩ :=
  fork (s:=⟨8,0x604130210c0a1907,2,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n04645 : Solved ⟨7,0x4130210c0a1907,3,0x1000101140000000000000000⟩ :=
  fork (s:=⟨7,0x4130210c0a1907,3,0x1000101140000000000000000⟩) (includeChild 66 n04646 (includeChild 68 n04647 (includeChild 72 n04648 (includeChild 80 n04649 (includeChild 96 n04651 (noneLeft _)))))) (by decide +kernel)
theorem n04655 : Solved ⟨10,0x5048444230210c0a1907,0,0x1000000000000000000000000⟩ :=
  identify 600 0xfecbda5473629801 0x5214063 (by decide +kernel)
theorem n04656 : Solved ⟨10,0x6048444230210c0a1907,0,0x0⟩ :=
  identify 651 0xedcbfa5736249810 0x4215063 (by decide +kernel)
theorem n04654 : Solved ⟨9,0x48444230210c0a1907,1,0x1000100000000000000000000⟩ :=
  fork (s:=⟨9,0x48444230210c0a1907,1,0x1000100000000000000000000⟩) (includeChild 80 n04655 (includeChild 96 n04656 (noneLeft _))) (by decide +kernel)
theorem n04658 : Solved ⟨10,0x6050444230210c0a1907,0,0x0⟩ :=
  identify 320 0xfdcbea5493276810 0x5321406 (by decide +kernel)
theorem n04657 : Solved ⟨9,0x50444230210c0a1907,1,0x1000000000000000000000000⟩ :=
  fork (s:=⟨9,0x50444230210c0a1907,1,0x1000000000000000000000000⟩) (includeChild 96 n04658 (noneLeft _)) (by decide +kernel)
theorem n04659 : Solved ⟨9,0x60444230210c0a1907,1,0x0⟩ :=
  fork (s:=⟨9,0x60444230210c0a1907,1,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n04653 : Solved ⟨8,0x444230210c0a1907,2,0x1000101000000000000000000⟩ :=
  fork (s:=⟨8,0x444230210c0a1907,2,0x1000101000000000000000000⟩) (includeChild 72 n04654 (includeChild 80 n04657 (includeChild 96 n04659 (noneLeft _)))) (by decide +kernel)
theorem n04662 : Solved ⟨10,0x6050484230210c0a1907,0,0x0⟩ :=
  identify 821 0xdcfeba3549862701 0x2541063 (by decide +kernel)
theorem n04661 : Solved ⟨9,0x50484230210c0a1907,1,0x1000000000000000000000000⟩ :=
  fork (s:=⟨9,0x50484230210c0a1907,1,0x1000000000000000000000000⟩) (includeChild 96 n04662 (noneLeft _)) (by decide +kernel)
theorem n04663 : Solved ⟨9,0x60484230210c0a1907,1,0x0⟩ :=
  fork (s:=⟨9,0x60484230210c0a1907,1,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n04660 : Solved ⟨8,0x484230210c0a1907,2,0x1000100000000000000000000⟩ :=
  fork (s:=⟨8,0x484230210c0a1907,2,0x1000100000000000000000000⟩) (includeChild 80 n04661 (includeChild 96 n04663 (noneLeft _))) (by decide +kernel)
theorem n04665 : Solved ⟨9,0x60504230210c0a1907,1,0x0⟩ :=
  fork (s:=⟨9,0x60504230210c0a1907,1,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n04664 : Solved ⟨8,0x504230210c0a1907,2,0x1000000000000000000000000⟩ :=
  fork (s:=⟨8,0x504230210c0a1907,2,0x1000000000000000000000000⟩) (includeChild 96 n04665 (noneLeft _)) (by decide +kernel)
theorem n04666 : Solved ⟨8,0x604230210c0a1907,2,0x0⟩ :=
  fork (s:=⟨8,0x604230210c0a1907,2,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n04652 : Solved ⟨7,0x4230210c0a1907,3,0x1000101100000000000000000⟩ :=
  fork (s:=⟨7,0x4230210c0a1907,3,0x1000101100000000000000000⟩) (includeChild 68 n04653 (includeChild 72 n04660 (includeChild 80 n04664 (includeChild 96 n04666 (noneLeft _))))) (by decide +kernel)
theorem n04667 : Solved ⟨7,0x4430210c0a1907,3,0x1000101000000000000000000⟩ :=
  smaller 0x6542310 0x6543120 6 (by decide +kernel)
theorem n04670 : Solved ⟨9,0x60504830210c0a1907,1,0x0⟩ :=
  fork (s:=⟨9,0x60504830210c0a1907,1,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n04669 : Solved ⟨8,0x504830210c0a1907,2,0x1000000000000000000000000⟩ :=
  fork (s:=⟨8,0x504830210c0a1907,2,0x1000000000000000000000000⟩) (includeChild 96 n04670 (noneLeft _)) (by decide +kernel)
theorem n04671 : Solved ⟨8,0x604830210c0a1907,2,0x0⟩ :=
  fork (s:=⟨8,0x604830210c0a1907,2,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n04668 : Solved ⟨7,0x4830210c0a1907,3,0x1000100000000000000000000⟩ :=
  fork (s:=⟨7,0x4830210c0a1907,3,0x1000100000000000000000000⟩) (includeChild 80 n04669 (includeChild 96 n04671 (noneLeft _))) (by decide +kernel)
theorem n04673 : Solved ⟨8,0x605030210c0a1907,2,0x0⟩ :=
  fork (s:=⟨8,0x605030210c0a1907,2,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n04672 : Solved ⟨7,0x5030210c0a1907,3,0x1000000000000000000000000⟩ :=
  fork (s:=⟨7,0x5030210c0a1907,3,0x1000000000000000000000000⟩) (includeChild 96 n04673 (noneLeft _)) (by decide +kernel)
theorem n04674 : Solved ⟨7,0x6030210c0a1907,3,0x0⟩ :=
  fork (s:=⟨7,0x6030210c0a1907,3,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n04644 : Solved ⟨6,0x30210c0a1907,4,0x1000101160000000000000000⟩ :=
  fork (s:=⟨6,0x30210c0a1907,4,0x1000101160000000000000000⟩) (includeChild 65 n04645 (includeChild 66 n04652 (includeChild 68 n04667 (includeChild 72 n04668 (includeChild 80 n04672 (includeChild 96 n04674 (noneLeft _))))))) (by decide +kernel)
theorem n04676 : Solved ⟨7,0x4241210c0a1907,3,0x1000101100000000000000000⟩ :=
  smaller 0x4653210 0x5643210 5 (by decide +kernel)
theorem n04677 : Solved ⟨7,0x4441210c0a1907,3,0x1000101000000000000000000⟩ :=
  smaller 0x4653210 0x5643210 5 (by decide +kernel)
theorem n04678 : Solved ⟨7,0x4841210c0a1907,3,0x1000100000000000000000000⟩ :=
  smaller 0x4653210 0x5643210 5 (by decide +kernel)
theorem n04679 : Solved ⟨7,0x5041210c0a1907,3,0x1000000000000000000000000⟩ :=
  smaller 0x4653210 0x5643210 5 (by decide +kernel)
theorem n04680 : Solved ⟨7,0x6041210c0a1907,3,0x0⟩ :=
  fork (s:=⟨7,0x6041210c0a1907,3,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n04675 : Solved ⟨6,0x41210c0a1907,4,0x1000101140000000000000000⟩ :=
  fork (s:=⟨6,0x41210c0a1907,4,0x1000101140000000000000000⟩) (includeChild 66 n04676 (includeChild 68 n04677 (includeChild 72 n04678 (includeChild 80 n04679 (includeChild 96 n04680 (noneLeft _)))))) (by decide +kernel)
theorem n04685 : Solved ⟨10,0x6050484442210c0a1907,0,0x0⟩ :=
  overfull 6 (by decide +kernel)
theorem n04684 : Solved ⟨9,0x50484442210c0a1907,1,0x1000000000000000000000000⟩ :=
  fork (s:=⟨9,0x50484442210c0a1907,1,0x1000000000000000000000000⟩) (includeChild 96 n04685 (noneLeft _)) (by decide +kernel)
theorem n04686 : Solved ⟨9,0x60484442210c0a1907,1,0x0⟩ :=
  fork (s:=⟨9,0x60484442210c0a1907,1,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n04683 : Solved ⟨8,0x484442210c0a1907,2,0x1000100000000000000000000⟩ :=
  fork (s:=⟨8,0x484442210c0a1907,2,0x1000100000000000000000000⟩) (includeChild 80 n04684 (includeChild 96 n04686 (noneLeft _))) (by decide +kernel)
theorem n04688 : Solved ⟨9,0x60504442210c0a1907,1,0x0⟩ :=
  fork (s:=⟨9,0x60504442210c0a1907,1,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n04687 : Solved ⟨8,0x504442210c0a1907,2,0x1000000000000000000000000⟩ :=
  fork (s:=⟨8,0x504442210c0a1907,2,0x1000000000000000000000000⟩) (includeChild 96 n04688 (noneLeft _)) (by decide +kernel)
theorem n04689 : Solved ⟨8,0x604442210c0a1907,2,0x0⟩ :=
  fork (s:=⟨8,0x604442210c0a1907,2,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n04682 : Solved ⟨7,0x4442210c0a1907,3,0x1000101000000000000000000⟩ :=
  fork (s:=⟨7,0x4442210c0a1907,3,0x1000101000000000000000000⟩) (includeChild 72 n04683 (includeChild 80 n04687 (includeChild 96 n04689 (noneLeft _)))) (by decide +kernel)
theorem n04692 : Solved ⟨9,0x60504842210c0a1907,1,0x0⟩ :=
  fork (s:=⟨9,0x60504842210c0a1907,1,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n04691 : Solved ⟨8,0x504842210c0a1907,2,0x1000000000000000000000000⟩ :=
  fork (s:=⟨8,0x504842210c0a1907,2,0x1000000000000000000000000⟩) (includeChild 96 n04692 (noneLeft _)) (by decide +kernel)
theorem n04693 : Solved ⟨8,0x604842210c0a1907,2,0x0⟩ :=
  fork (s:=⟨8,0x604842210c0a1907,2,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n04690 : Solved ⟨7,0x4842210c0a1907,3,0x1000100000000000000000000⟩ :=
  fork (s:=⟨7,0x4842210c0a1907,3,0x1000100000000000000000000⟩) (includeChild 80 n04691 (includeChild 96 n04693 (noneLeft _))) (by decide +kernel)
theorem n04695 : Solved ⟨8,0x605042210c0a1907,2,0x0⟩ :=
  fork (s:=⟨8,0x605042210c0a1907,2,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n04694 : Solved ⟨7,0x5042210c0a1907,3,0x1000000000000000000000000⟩ :=
  fork (s:=⟨7,0x5042210c0a1907,3,0x1000000000000000000000000⟩) (includeChild 96 n04695 (noneLeft _)) (by decide +kernel)
theorem n04696 : Solved ⟨7,0x6042210c0a1907,3,0x0⟩ :=
  fork (s:=⟨7,0x6042210c0a1907,3,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n04681 : Solved ⟨6,0x42210c0a1907,4,0x1000101100000000000000000⟩ :=
  fork (s:=⟨6,0x42210c0a1907,4,0x1000101100000000000000000⟩) (includeChild 68 n04682 (includeChild 72 n04690 (includeChild 80 n04694 (includeChild 96 n04696 (noneLeft _))))) (by decide +kernel)
theorem n04697 : Solved ⟨6,0x44210c0a1907,4,0x1000101000000000000000000⟩ :=
  smaller 0x542310 0x6543120 5 (by decide +kernel)
theorem n04700 : Solved ⟨8,0x605048210c0a1907,2,0x0⟩ :=
  fork (s:=⟨8,0x605048210c0a1907,2,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n04699 : Solved ⟨7,0x5048210c0a1907,3,0x1000000000000000000000000⟩ :=
  fork (s:=⟨7,0x5048210c0a1907,3,0x1000000000000000000000000⟩) (includeChild 96 n04700 (noneLeft _)) (by decide +kernel)
theorem n04701 : Solved ⟨7,0x6048210c0a1907,3,0x0⟩ :=
  fork (s:=⟨7,0x6048210c0a1907,3,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n04698 : Solved ⟨6,0x48210c0a1907,4,0x1000100000000000000000000⟩ :=
  fork (s:=⟨6,0x48210c0a1907,4,0x1000100000000000000000000⟩) (includeChild 80 n04699 (includeChild 96 n04701 (noneLeft _))) (by decide +kernel)
theorem n04703 : Solved ⟨7,0x6050210c0a1907,3,0x0⟩ :=
  fork (s:=⟨7,0x6050210c0a1907,3,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n04702 : Solved ⟨6,0x50210c0a1907,4,0x1000000000000000000000000⟩ :=
  fork (s:=⟨6,0x50210c0a1907,4,0x1000000000000000000000000⟩) (includeChild 96 n04703 (noneLeft _)) (by decide +kernel)
theorem n04704 : Solved ⟨6,0x60210c0a1907,4,0x0⟩ :=
  fork (s:=⟨6,0x60210c0a1907,4,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n04384 : Solved ⟨5,0x210c0a1907,5,0x1000101160001011400000000⟩ :=
  fork (s:=⟨5,0x210c0a1907,5,0x1000101160001011400000000⟩) (includeChild 34 n04385 (includeChild 36 n04598 (includeChild 40 n04599 (includeChild 48 n04644 (includeChild 65 n04675 (includeChild 66 n04681 (includeChild 68 n04697 (includeChild 72 n04698 (includeChild 80 n04702 (includeChild 96 n04704 (noneLeft _))))))))))) (by decide +kernel)
end Prism.Frontier
end

section
set_option genInjectivity false
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 16384
namespace Prism.Frontier
theorem n04709 : Solved ⟨9,0x41302824220c0a1907,1,0x1000101140000000000000000⟩ :=
  smaller 0x765483210 0x5643210 4 (by decide +kernel)
theorem n04711 : Solved ⟨10,0x4442302824220c0a1907,0,0x1000101000000000000000000⟩ :=
  identify 174 0xfebadc8976452310 0x6045312 (by decide +kernel)
theorem n04712 : Solved ⟨10,0x4842302824220c0a1907,0,0x1000100000000000000000000⟩ :=
  overfull 3 (by decide +kernel)
theorem n04713 : Solved ⟨10,0x5042302824220c0a1907,0,0x1000000000000000000000000⟩ :=
  identify 567 0xfebacd9853764201 0x6024531 (by decide +kernel)
theorem n04714 : Solved ⟨10,0x6042302824220c0a1907,0,0x0⟩ :=
  overfull 5 (by decide +kernel)
theorem n04710 : Solved ⟨9,0x42302824220c0a1907,1,0x1000101100000000000000000⟩ :=
  fork (s:=⟨9,0x42302824220c0a1907,1,0x1000101100000000000000000⟩) (includeChild 68 n04711 (includeChild 72 n04712 (includeChild 80 n04713 (includeChild 96 n04714 (noneLeft _))))) (by decide +kernel)
theorem n04715 : Solved ⟨9,0x44302824220c0a1907,1,0x1000101000000000000000000⟩ :=
  smaller 0x876452310 0x6543120 8 (by decide +kernel)
theorem n04716 : Solved ⟨9,0x48302824220c0a1907,1,0x1000100000000000000000000⟩ :=
  overfull 3 (by decide +kernel)
theorem n04718 : Solved ⟨10,0x6050302824220c0a1907,0,0x0⟩ :=
  overfull 5 (by decide +kernel)
theorem n04717 : Solved ⟨9,0x50302824220c0a1907,1,0x1000000000000000000000000⟩ :=
  fork (s:=⟨9,0x50302824220c0a1907,1,0x1000000000000000000000000⟩) (includeChild 96 n04718 (noneLeft _)) (by decide +kernel)
theorem n04719 : Solved ⟨9,0x60302824220c0a1907,1,0x0⟩ :=
  overfull 5 (by decide +kernel)
theorem n04708 : Solved ⟨8,0x302824220c0a1907,2,0x1000101160000000000000000⟩ :=
  fork (s:=⟨8,0x302824220c0a1907,2,0x1000101160000000000000000⟩) (includeChild 65 n04709 (includeChild 66 n04710 (includeChild 68 n04715 (includeChild 72 n04716 (includeChild 80 n04717 (includeChild 96 n04719 (noneLeft _))))))) (by decide +kernel)
theorem n04720 : Solved ⟨8,0x412824220c0a1907,2,0x1000101140000000000000000⟩ :=
  smaller 0x65473210 0x5643210 4 (by decide +kernel)
theorem n04723 : Solved ⟨10,0x4844422824220c0a1907,0,0x1000100000000000000000000⟩ :=
  overfull 3 (by decide +kernel)
theorem n04724 : Solved ⟨10,0x5044422824220c0a1907,0,0x1000000000000000000000000⟩ :=
  identify 1021 0xbadcef9546873210 0x456213 (by decide +kernel)
theorem n04725 : Solved ⟨10,0x6044422824220c0a1907,0,0x0⟩ :=
  identify 974 0xedcbaf9875463210 0x4065213 (by decide +kernel)
theorem n04722 : Solved ⟨9,0x44422824220c0a1907,1,0x1000101000000000000000000⟩ :=
  fork (s:=⟨9,0x44422824220c0a1907,1,0x1000101000000000000000000⟩) (includeChild 72 n04723 (includeChild 80 n04724 (includeChild 96 n04725 (noneLeft _)))) (by decide +kernel)
theorem n04726 : Solved ⟨9,0x48422824220c0a1907,1,0x1000100000000000000000000⟩ :=
  overfull 3 (by decide +kernel)
theorem n04728 : Solved ⟨10,0x6050422824220c0a1907,0,0x0⟩ :=
  identify 1035 0xedbacf8539746210 0x4026513 (by decide +kernel)
theorem n04727 : Solved ⟨9,0x50422824220c0a1907,1,0x1000000000000000000000000⟩ :=
  fork (s:=⟨9,0x50422824220c0a1907,1,0x1000000000000000000000000⟩) (includeChild 96 n04728 (noneLeft _)) (by decide +kernel)
theorem n04729 : Solved ⟨9,0x60422824220c0a1907,1,0x0⟩ :=
  fork (s:=⟨9,0x60422824220c0a1907,1,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n04721 : Solved ⟨8,0x422824220c0a1907,2,0x1000101100000000000000000⟩ :=
  fork (s:=⟨8,0x422824220c0a1907,2,0x1000101100000000000000000⟩) (includeChild 68 n04722 (includeChild 72 n04726 (includeChild 80 n04727 (includeChild 96 n04729 (noneLeft _))))) (by decide +kernel)
theorem n04730 : Solved ⟨8,0x442824220c0a1907,2,0x1000101000000000000000000⟩ :=
  smaller 0x76452310 0x6543120 7 (by decide +kernel)
theorem n04731 : Solved ⟨8,0x482824220c0a1907,2,0x1000100000000000000000000⟩ :=
  overfull 3 (by decide +kernel)
theorem n04733 : Solved ⟨9,0x60502824220c0a1907,1,0x0⟩ :=
  fork (s:=⟨9,0x60502824220c0a1907,1,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n04732 : Solved ⟨8,0x502824220c0a1907,2,0x1000000000000000000000000⟩ :=
  fork (s:=⟨8,0x502824220c0a1907,2,0x1000000000000000000000000⟩) (includeChild 96 n04733 (noneLeft _)) (by decide +kernel)
theorem n04734 : Solved ⟨8,0x602824220c0a1907,2,0x0⟩ :=
  fork (s:=⟨8,0x602824220c0a1907,2,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n04707 : Solved ⟨7,0x2824220c0a1907,3,0x1000101160001000000000000⟩ :=
  fork (s:=⟨7,0x2824220c0a1907,3,0x1000101160001000000000000⟩) (includeChild 48 n04708 (includeChild 65 n04720 (includeChild 66 n04721 (includeChild 68 n04730 (includeChild 72 n04731 (includeChild 80 n04732 (includeChild 96 n04734 (noneLeft _)))))))) (by decide +kernel)
theorem n04736 : Solved ⟨8,0x413024220c0a1907,2,0x1000101140000000000000000⟩ :=
  smaller 0x65473210 0x5643210 4 (by decide +kernel)
theorem n04739 : Solved ⟨10,0x4844423024220c0a1907,0,0x1000100000000000000000000⟩ :=
  smaller 0x6549873210 0x5643210 6 (by decide +kernel)
theorem n04740 : Solved ⟨10,0x5044423024220c0a1907,0,0x1000000000000000000000000⟩ :=
  identify 841 0xbaefcd6459782310 0x563412 (by decide +kernel)
theorem n04741 : Solved ⟨10,0x6044423024220c0a1907,0,0x0⟩ :=
  identify 1103 0xedbafc6879325410 0x4063215 (by decide +kernel)
theorem n04738 : Solved ⟨9,0x44423024220c0a1907,1,0x1000101000000000000000000⟩ :=
  fork (s:=⟨9,0x44423024220c0a1907,1,0x1000101000000000000000000⟩) (includeChild 72 n04739 (includeChild 80 n04740 (includeChild 96 n04741 (noneLeft _)))) (by decide +kernel)
theorem n04743 : Solved ⟨10,0x5048423024220c0a1907,0,0x1000000000000000000000000⟩ :=
  identify 754 0xbafecd9875643201 0x652431 (by decide +kernel)
theorem n04744 : Solved ⟨10,0x6048423024220c0a1907,0,0x0⟩ :=
  identify 1002 0xedbafc6798534210 0x4062153 (by decide +kernel)
theorem n04742 : Solved ⟨9,0x48423024220c0a1907,1,0x1000100000000000000000000⟩ :=
  fork (s:=⟨9,0x48423024220c0a1907,1,0x1000100000000000000000000⟩) (includeChild 80 n04743 (includeChild 96 n04744 (noneLeft _))) (by decide +kernel)
theorem n04746 : Solved ⟨10,0x6050423024220c0a1907,0,0x0⟩ :=
  identify 909 0xbafcde8973526401 0x623451 (by decide +kernel)
theorem n04745 : Solved ⟨9,0x50423024220c0a1907,1,0x1000000000000000000000000⟩ :=
  fork (s:=⟨9,0x50423024220c0a1907,1,0x1000000000000000000000000⟩) (includeChild 96 n04746 (noneLeft _)) (by decide +kernel)
theorem n04747 : Solved ⟨9,0x60423024220c0a1907,1,0x0⟩ :=
  fork (s:=⟨9,0x60423024220c0a1907,1,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n04737 : Solved ⟨8,0x423024220c0a1907,2,0x1000101100000000000000000⟩ :=
  fork (s:=⟨8,0x423024220c0a1907,2,0x1000101100000000000000000⟩) (includeChild 68 n04738 (includeChild 72 n04742 (includeChild 80 n04745 (includeChild 96 n04747 (noneLeft _))))) (by decide +kernel)
theorem n04748 : Solved ⟨8,0x443024220c0a1907,2,0x1000101000000000000000000⟩ :=
  smaller 0x76452310 0x6543120 7 (by decide +kernel)
theorem n04751 : Solved ⟨10,0x6050483024220c0a1907,0,0x0⟩ :=
  identify 911 0xbafedc8976534210 0x642153 (by decide +kernel)
theorem n04750 : Solved ⟨9,0x50483024220c0a1907,1,0x1000000000000000000000000⟩ :=
  fork (s:=⟨9,0x50483024220c0a1907,1,0x1000000000000000000000000⟩) (includeChild 96 n04751 (noneLeft _)) (by decide +kernel)
theorem n04752 : Solved ⟨9,0x60483024220c0a1907,1,0x0⟩ :=
  fork (s:=⟨9,0x60483024220c0a1907,1,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n04749 : Solved ⟨8,0x483024220c0a1907,2,0x1000100000000000000000000⟩ :=
  fork (s:=⟨8,0x483024220c0a1907,2,0x1000100000000000000000000⟩) (includeChild 80 n04750 (includeChild 96 n04752 (noneLeft _))) (by decide +kernel)
theorem n04754 : Solved ⟨9,0x60503024220c0a1907,1,0x0⟩ :=
  fork (s:=⟨9,0x60503024220c0a1907,1,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n04753 : Solved ⟨8,0x503024220c0a1907,2,0x1000000000000000000000000⟩ :=
  fork (s:=⟨8,0x503024220c0a1907,2,0x1000000000000000000000000⟩) (includeChild 96 n04754 (noneLeft _)) (by decide +kernel)
theorem n04755 : Solved ⟨8,0x603024220c0a1907,2,0x0⟩ :=
  fork (s:=⟨8,0x603024220c0a1907,2,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n04735 : Solved ⟨7,0x3024220c0a1907,3,0x1000101160000000000000000⟩ :=
  fork (s:=⟨7,0x3024220c0a1907,3,0x1000101160000000000000000⟩) (includeChild 65 n04736 (includeChild 66 n04737 (includeChild 68 n04748 (includeChild 72 n04749 (includeChild 80 n04753 (includeChild 96 n04755 (noneLeft _))))))) (by decide +kernel)
theorem n04756 : Solved ⟨7,0x4124220c0a1907,3,0x1000101140000000000000000⟩ :=
  smaller 0x5463210 0x5643210 4 (by decide +kernel)
theorem n04759 : Solved ⟨9,0x48444224220c0a1907,1,0x1000100000000000000000000⟩ :=
  smaller 0x548763210 0x5643210 6 (by decide +kernel)
theorem n04760 : Solved ⟨9,0x50444224220c0a1907,1,0x1000000000000000000000000⟩ :=
  smaller 0x548763210 0x5643210 6 (by decide +kernel)
theorem n04761 : Solved ⟨9,0x60444224220c0a1907,1,0x0⟩ :=
  fork (s:=⟨9,0x60444224220c0a1907,1,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n04758 : Solved ⟨8,0x444224220c0a1907,2,0x1000101000000000000000000⟩ :=
  fork (s:=⟨8,0x444224220c0a1907,2,0x1000101000000000000000000⟩) (includeChild 72 n04759 (includeChild 80 n04760 (includeChild 96 n04761 (noneLeft _)))) (by decide +kernel)
theorem n04764 : Solved ⟨10,0x6050484224220c0a1907,0,0x0⟩ :=
  identify 1005 0xedbafc8549362710 0x4052163 (by decide +kernel)
theorem n04763 : Solved ⟨9,0x50484224220c0a1907,1,0x1000000000000000000000000⟩ :=
  fork (s:=⟨9,0x50484224220c0a1907,1,0x1000000000000000000000000⟩) (includeChild 96 n04764 (noneLeft _)) (by decide +kernel)
theorem n04765 : Solved ⟨9,0x60484224220c0a1907,1,0x0⟩ :=
  fork (s:=⟨9,0x60484224220c0a1907,1,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n04762 : Solved ⟨8,0x484224220c0a1907,2,0x1000100000000000000000000⟩ :=
  fork (s:=⟨8,0x484224220c0a1907,2,0x1000100000000000000000000⟩) (includeChild 80 n04763 (includeChild 96 n04765 (noneLeft _))) (by decide +kernel)
theorem n04767 : Solved ⟨9,0x60504224220c0a1907,1,0x0⟩ :=
  fork (s:=⟨9,0x60504224220c0a1907,1,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n04766 : Solved ⟨8,0x504224220c0a1907,2,0x1000000000000000000000000⟩ :=
  fork (s:=⟨8,0x504224220c0a1907,2,0x1000000000000000000000000⟩) (includeChild 96 n04767 (noneLeft _)) (by decide +kernel)
theorem n04768 : Solved ⟨8,0x604224220c0a1907,2,0x0⟩ :=
  fork (s:=⟨8,0x604224220c0a1907,2,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n04757 : Solved ⟨7,0x4224220c0a1907,3,0x1000101100000000000000000⟩ :=
  fork (s:=⟨7,0x4224220c0a1907,3,0x1000101100000000000000000⟩) (includeChild 68 n04758 (includeChild 72 n04762 (includeChild 80 n04766 (includeChild 96 n04768 (noneLeft _))))) (by decide +kernel)
theorem n04769 : Solved ⟨7,0x4424220c0a1907,3,0x1000101000000000000000000⟩ :=
  smaller 0x6452310 0x6543120 6 (by decide +kernel)
theorem n04772 : Solved ⟨9,0x60504824220c0a1907,1,0x0⟩ :=
  fork (s:=⟨9,0x60504824220c0a1907,1,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n04771 : Solved ⟨8,0x504824220c0a1907,2,0x1000000000000000000000000⟩ :=
  fork (s:=⟨8,0x504824220c0a1907,2,0x1000000000000000000000000⟩) (includeChild 96 n04772 (noneLeft _)) (by decide +kernel)
theorem n04773 : Solved ⟨8,0x604824220c0a1907,2,0x0⟩ :=
  fork (s:=⟨8,0x604824220c0a1907,2,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n04770 : Solved ⟨7,0x4824220c0a1907,3,0x1000100000000000000000000⟩ :=
  fork (s:=⟨7,0x4824220c0a1907,3,0x1000100000000000000000000⟩) (includeChild 80 n04771 (includeChild 96 n04773 (noneLeft _))) (by decide +kernel)
theorem n04775 : Solved ⟨8,0x605024220c0a1907,2,0x0⟩ :=
  fork (s:=⟨8,0x605024220c0a1907,2,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n04774 : Solved ⟨7,0x5024220c0a1907,3,0x1000000000000000000000000⟩ :=
  fork (s:=⟨7,0x5024220c0a1907,3,0x1000000000000000000000000⟩) (includeChild 96 n04775 (noneLeft _)) (by decide +kernel)
theorem n04776 : Solved ⟨7,0x6024220c0a1907,3,0x0⟩ :=
  fork (s:=⟨7,0x6024220c0a1907,3,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n04706 : Solved ⟨6,0x24220c0a1907,4,0x1000101160001010000000000⟩ :=
  fork (s:=⟨6,0x24220c0a1907,4,0x1000101160001010000000000⟩) (includeChild 40 n04707 (includeChild 48 n04735 (includeChild 65 n04756 (includeChild 66 n04757 (includeChild 68 n04769 (includeChild 72 n04770 (includeChild 80 n04774 (includeChild 96 n04776 (noneLeft _))))))))) (by decide +kernel)
theorem n04779 : Solved ⟨8,0x413028220c0a1907,2,0x1000101140000000000000000⟩ :=
  smaller 0x65473210 0x5643210 4 (by decide +kernel)
theorem n04781 : Solved ⟨9,0x44423028220c0a1907,1,0x1000101000000000000000000⟩ :=
  smaller 0x654873210 0x5643210 5 (by decide +kernel)
theorem n04782 : Solved ⟨9,0x48423028220c0a1907,1,0x1000100000000000000000000⟩ :=
  overfull 3 (by decide +kernel)
theorem n04784 : Solved ⟨10,0x6050423028220c0a1907,0,0x0⟩ :=
  identify 1001 0xdcbafe3897654201 0x2064531 (by decide +kernel)
theorem n04783 : Solved ⟨9,0x50423028220c0a1907,1,0x1000000000000000000000000⟩ :=
  fork (s:=⟨9,0x50423028220c0a1907,1,0x1000000000000000000000000⟩) (includeChild 96 n04784 (noneLeft _)) (by decide +kernel)
theorem n04785 : Solved ⟨9,0x60423028220c0a1907,1,0x0⟩ :=
  fork (s:=⟨9,0x60423028220c0a1907,1,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n04780 : Solved ⟨8,0x423028220c0a1907,2,0x1000101100000000000000000⟩ :=
  fork (s:=⟨8,0x423028220c0a1907,2,0x1000101100000000000000000⟩) (includeChild 68 n04781 (includeChild 72 n04782 (includeChild 80 n04783 (includeChild 96 n04785 (noneLeft _))))) (by decide +kernel)
theorem n04787 : Solved ⟨9,0x48443028220c0a1907,1,0x1000100000000000000000000⟩ :=
  overfull 3 (by decide +kernel)
theorem n04789 : Solved ⟨10,0x6050443028220c0a1907,0,0x0⟩ :=
  identify 914 0xbafecd8796423510 0x641253 (by decide +kernel)
theorem n04788 : Solved ⟨9,0x50443028220c0a1907,1,0x1000000000000000000000000⟩ :=
  fork (s:=⟨9,0x50443028220c0a1907,1,0x1000000000000000000000000⟩) (includeChild 96 n04789 (noneLeft _)) (by decide +kernel)
theorem n04790 : Solved ⟨9,0x60443028220c0a1907,1,0x0⟩ :=
  fork (s:=⟨9,0x60443028220c0a1907,1,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n04786 : Solved ⟨8,0x443028220c0a1907,2,0x1000101000000000000000000⟩ :=
  fork (s:=⟨8,0x443028220c0a1907,2,0x1000101000000000000000000⟩) (includeChild 72 n04787 (includeChild 80 n04788 (includeChild 96 n04790 (noneLeft _)))) (by decide +kernel)
theorem n04791 : Solved ⟨8,0x483028220c0a1907,2,0x1000100000000000000000000⟩ :=
  overfull 3 (by decide +kernel)
theorem n04793 : Solved ⟨9,0x60503028220c0a1907,1,0x0⟩ :=
  fork (s:=⟨9,0x60503028220c0a1907,1,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n04792 : Solved ⟨8,0x503028220c0a1907,2,0x1000000000000000000000000⟩ :=
  fork (s:=⟨8,0x503028220c0a1907,2,0x1000000000000000000000000⟩) (includeChild 96 n04793 (noneLeft _)) (by decide +kernel)
theorem n04794 : Solved ⟨8,0x603028220c0a1907,2,0x0⟩ :=
  fork (s:=⟨8,0x603028220c0a1907,2,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n04778 : Solved ⟨7,0x3028220c0a1907,3,0x1000101160000000000000000⟩ :=
  fork (s:=⟨7,0x3028220c0a1907,3,0x1000101160000000000000000⟩) (includeChild 65 n04779 (includeChild 66 n04780 (includeChild 68 n04786 (includeChild 72 n04791 (includeChild 80 n04792 (includeChild 96 n04794 (noneLeft _))))))) (by decide +kernel)
theorem n04795 : Solved ⟨7,0x4128220c0a1907,3,0x1000101140000000000000000⟩ :=
  smaller 0x5463210 0x5643210 4 (by decide +kernel)
theorem n04797 : Solved ⟨8,0x444228220c0a1907,2,0x1000101000000000000000000⟩ :=
  smaller 0x54763210 0x5643210 5 (by decide +kernel)
theorem n04798 : Solved ⟨8,0x484228220c0a1907,2,0x1000100000000000000000000⟩ :=
  overfull 3 (by decide +kernel)
theorem n04800 : Solved ⟨9,0x60504228220c0a1907,1,0x0⟩ :=
  fork (s:=⟨9,0x60504228220c0a1907,1,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n04799 : Solved ⟨8,0x504228220c0a1907,2,0x1000000000000000000000000⟩ :=
  fork (s:=⟨8,0x504228220c0a1907,2,0x1000000000000000000000000⟩) (includeChild 96 n04800 (noneLeft _)) (by decide +kernel)
theorem n04801 : Solved ⟨8,0x604228220c0a1907,2,0x0⟩ :=
  fork (s:=⟨8,0x604228220c0a1907,2,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n04796 : Solved ⟨7,0x4228220c0a1907,3,0x1000101100000000000000000⟩ :=
  fork (s:=⟨7,0x4228220c0a1907,3,0x1000101100000000000000000⟩) (includeChild 68 n04797 (includeChild 72 n04798 (includeChild 80 n04799 (includeChild 96 n04801 (noneLeft _))))) (by decide +kernel)
theorem n04803 : Solved ⟨8,0x484428220c0a1907,2,0x1000100000000000000000000⟩ :=
  overfull 3 (by decide +kernel)
theorem n04805 : Solved ⟨9,0x60504428220c0a1907,1,0x0⟩ :=
  fork (s:=⟨9,0x60504428220c0a1907,1,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n04804 : Solved ⟨8,0x504428220c0a1907,2,0x1000000000000000000000000⟩ :=
  fork (s:=⟨8,0x504428220c0a1907,2,0x1000000000000000000000000⟩) (includeChild 96 n04805 (noneLeft _)) (by decide +kernel)
theorem n04806 : Solved ⟨8,0x604428220c0a1907,2,0x0⟩ :=
  fork (s:=⟨8,0x604428220c0a1907,2,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n04802 : Solved ⟨7,0x4428220c0a1907,3,0x1000101000000000000000000⟩ :=
  fork (s:=⟨7,0x4428220c0a1907,3,0x1000101000000000000000000⟩) (includeChild 72 n04803 (includeChild 80 n04804 (includeChild 96 n04806 (noneLeft _)))) (by decide +kernel)
theorem n04807 : Solved ⟨7,0x4828220c0a1907,3,0x1000100000000000000000000⟩ :=
  overfull 3 (by decide +kernel)
theorem n04809 : Solved ⟨8,0x605028220c0a1907,2,0x0⟩ :=
  fork (s:=⟨8,0x605028220c0a1907,2,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n04808 : Solved ⟨7,0x5028220c0a1907,3,0x1000000000000000000000000⟩ :=
  fork (s:=⟨7,0x5028220c0a1907,3,0x1000000000000000000000000⟩) (includeChild 96 n04809 (noneLeft _)) (by decide +kernel)
theorem n04810 : Solved ⟨7,0x6028220c0a1907,3,0x0⟩ :=
  fork (s:=⟨7,0x6028220c0a1907,3,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n04777 : Solved ⟨6,0x28220c0a1907,4,0x1000101160001000000000000⟩ :=
  fork (s:=⟨6,0x28220c0a1907,4,0x1000101160001000000000000⟩) (includeChild 48 n04778 (includeChild 65 n04795 (includeChild 66 n04796 (includeChild 68 n04802 (includeChild 72 n04807 (includeChild 80 n04808 (includeChild 96 n04810 (noneLeft _)))))))) (by decide +kernel)
theorem n04812 : Solved ⟨7,0x4130220c0a1907,3,0x1000101140000000000000000⟩ :=
  smaller 0x5463210 0x5643210 4 (by decide +kernel)
theorem n04814 : Solved ⟨8,0x444230220c0a1907,2,0x1000101000000000000000000⟩ :=
  smaller 0x54763210 0x5643210 5 (by decide +kernel)
theorem n04815 : Solved ⟨8,0x484230220c0a1907,2,0x1000100000000000000000000⟩ :=
  smaller 0x54763210 0x5643210 5 (by decide +kernel)
theorem n04817 : Solved ⟨9,0x60504230220c0a1907,1,0x0⟩ :=
  fork (s:=⟨9,0x60504230220c0a1907,1,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n04816 : Solved ⟨8,0x504230220c0a1907,2,0x1000000000000000000000000⟩ :=
  fork (s:=⟨8,0x504230220c0a1907,2,0x1000000000000000000000000⟩) (includeChild 96 n04817 (noneLeft _)) (by decide +kernel)
theorem n04818 : Solved ⟨8,0x604230220c0a1907,2,0x0⟩ :=
  fork (s:=⟨8,0x604230220c0a1907,2,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n04813 : Solved ⟨7,0x4230220c0a1907,3,0x1000101100000000000000000⟩ :=
  fork (s:=⟨7,0x4230220c0a1907,3,0x1000101100000000000000000⟩) (includeChild 68 n04814 (includeChild 72 n04815 (includeChild 80 n04816 (includeChild 96 n04818 (noneLeft _))))) (by decide +kernel)
theorem n04820 : Solved ⟨8,0x484430220c0a1907,2,0x1000100000000000000000000⟩ :=
  smaller 0x54762310 0x5643120 5 (by decide +kernel)
theorem n04822 : Solved ⟨9,0x60504430220c0a1907,1,0x0⟩ :=
  fork (s:=⟨9,0x60504430220c0a1907,1,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n04821 : Solved ⟨8,0x504430220c0a1907,2,0x1000000000000000000000000⟩ :=
  fork (s:=⟨8,0x504430220c0a1907,2,0x1000000000000000000000000⟩) (includeChild 96 n04822 (noneLeft _)) (by decide +kernel)
theorem n04823 : Solved ⟨8,0x604430220c0a1907,2,0x0⟩ :=
  fork (s:=⟨8,0x604430220c0a1907,2,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n04819 : Solved ⟨7,0x4430220c0a1907,3,0x1000101000000000000000000⟩ :=
  fork (s:=⟨7,0x4430220c0a1907,3,0x1000101000000000000000000⟩) (includeChild 72 n04820 (includeChild 80 n04821 (includeChild 96 n04823 (noneLeft _)))) (by decide +kernel)
theorem n04826 : Solved ⟨9,0x60504830220c0a1907,1,0x0⟩ :=
  fork (s:=⟨9,0x60504830220c0a1907,1,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n04825 : Solved ⟨8,0x504830220c0a1907,2,0x1000000000000000000000000⟩ :=
  fork (s:=⟨8,0x504830220c0a1907,2,0x1000000000000000000000000⟩) (includeChild 96 n04826 (noneLeft _)) (by decide +kernel)
theorem n04827 : Solved ⟨8,0x604830220c0a1907,2,0x0⟩ :=
  fork (s:=⟨8,0x604830220c0a1907,2,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n04824 : Solved ⟨7,0x4830220c0a1907,3,0x1000100000000000000000000⟩ :=
  fork (s:=⟨7,0x4830220c0a1907,3,0x1000100000000000000000000⟩) (includeChild 80 n04825 (includeChild 96 n04827 (noneLeft _))) (by decide +kernel)
theorem n04829 : Solved ⟨8,0x605030220c0a1907,2,0x0⟩ :=
  fork (s:=⟨8,0x605030220c0a1907,2,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n04828 : Solved ⟨7,0x5030220c0a1907,3,0x1000000000000000000000000⟩ :=
  fork (s:=⟨7,0x5030220c0a1907,3,0x1000000000000000000000000⟩) (includeChild 96 n04829 (noneLeft _)) (by decide +kernel)
theorem n04830 : Solved ⟨7,0x6030220c0a1907,3,0x0⟩ :=
  fork (s:=⟨7,0x6030220c0a1907,3,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n04811 : Solved ⟨6,0x30220c0a1907,4,0x1000101160000000000000000⟩ :=
  fork (s:=⟨6,0x30220c0a1907,4,0x1000101160000000000000000⟩) (includeChild 65 n04812 (includeChild 66 n04813 (includeChild 68 n04819 (includeChild 72 n04824 (includeChild 80 n04828 (includeChild 96 n04830 (noneLeft _))))))) (by decide +kernel)
theorem n04831 : Solved ⟨6,0x41220c0a1907,4,0x1000101140000000000000000⟩ :=
  smaller 0x453210 0x5643210 4 (by decide +kernel)
theorem n04833 : Solved ⟨7,0x4442220c0a1907,3,0x1000101000000000000000000⟩ :=
  smaller 0x4653210 0x5643210 5 (by decide +kernel)
theorem n04834 : Solved ⟨7,0x4842220c0a1907,3,0x1000100000000000000000000⟩ :=
  smaller 0x4653210 0x5643210 5 (by decide +kernel)
theorem n04835 : Solved ⟨7,0x5042220c0a1907,3,0x1000000000000000000000000⟩ :=
  smaller 0x4653210 0x5643210 5 (by decide +kernel)
theorem n04836 : Solved ⟨7,0x6042220c0a1907,3,0x0⟩ :=
  fork (s:=⟨7,0x6042220c0a1907,3,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n04832 : Solved ⟨6,0x42220c0a1907,4,0x1000101100000000000000000⟩ :=
  fork (s:=⟨6,0x42220c0a1907,4,0x1000101100000000000000000⟩) (includeChild 68 n04833 (includeChild 72 n04834 (includeChild 80 n04835 (includeChild 96 n04836 (noneLeft _))))) (by decide +kernel)
theorem n04838 : Solved ⟨7,0x4844220c0a1907,3,0x1000100000000000000000000⟩ :=
  smaller 0x4652310 0x5643120 5 (by decide +kernel)
theorem n04839 : Solved ⟨7,0x5044220c0a1907,3,0x1000000000000000000000000⟩ :=
  smaller 0x4652310 0x5643120 5 (by decide +kernel)
theorem n04840 : Solved ⟨7,0x6044220c0a1907,3,0x0⟩ :=
  fork (s:=⟨7,0x6044220c0a1907,3,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n04837 : Solved ⟨6,0x44220c0a1907,4,0x1000101000000000000000000⟩ :=
  fork (s:=⟨6,0x44220c0a1907,4,0x1000101000000000000000000⟩) (includeChild 72 n04838 (includeChild 80 n04839 (includeChild 96 n04840 (noneLeft _)))) (by decide +kernel)
theorem n04843 : Solved ⟨8,0x605048220c0a1907,2,0x0⟩ :=
  fork (s:=⟨8,0x605048220c0a1907,2,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n04842 : Solved ⟨7,0x5048220c0a1907,3,0x1000000000000000000000000⟩ :=
  fork (s:=⟨7,0x5048220c0a1907,3,0x1000000000000000000000000⟩) (includeChild 96 n04843 (noneLeft _)) (by decide +kernel)
theorem n04844 : Solved ⟨7,0x6048220c0a1907,3,0x0⟩ :=
  fork (s:=⟨7,0x6048220c0a1907,3,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n04841 : Solved ⟨6,0x48220c0a1907,4,0x1000100000000000000000000⟩ :=
  fork (s:=⟨6,0x48220c0a1907,4,0x1000100000000000000000000⟩) (includeChild 80 n04842 (includeChild 96 n04844 (noneLeft _))) (by decide +kernel)
theorem n04846 : Solved ⟨7,0x6050220c0a1907,3,0x0⟩ :=
  fork (s:=⟨7,0x6050220c0a1907,3,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n04845 : Solved ⟨6,0x50220c0a1907,4,0x1000000000000000000000000⟩ :=
  fork (s:=⟨6,0x50220c0a1907,4,0x1000000000000000000000000⟩) (includeChild 96 n04846 (noneLeft _)) (by decide +kernel)
theorem n04847 : Solved ⟨6,0x60220c0a1907,4,0x0⟩ :=
  fork (s:=⟨6,0x60220c0a1907,4,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n04705 : Solved ⟨5,0x220c0a1907,5,0x1000101160001011000000000⟩ :=
  fork (s:=⟨5,0x220c0a1907,5,0x1000101160001011000000000⟩) (includeChild 36 n04706 (includeChild 40 n04777 (includeChild 48 n04811 (includeChild 65 n04831 (includeChild 66 n04832 (includeChild 68 n04837 (includeChild 72 n04841 (includeChild 80 n04845 (includeChild 96 n04847 (noneLeft _)))))))))) (by decide +kernel)
theorem n04848 : Solved ⟨5,0x240c0a1907,5,0x1000101160001010000000000⟩ :=
  smaller 0x42310 0x6543120 4 (by decide +kernel)
theorem n04851 : Solved ⟨7,0x4130280c0a1907,3,0x1000101140000000000000000⟩ :=
  smaller 0x5463210 0x5643210 4 (by decide +kernel)
theorem n04852 : Solved ⟨7,0x4230280c0a1907,3,0x1000101100000000000000000⟩ :=
  smaller 0x5463210 0x5643210 4 (by decide +kernel)
theorem n04853 : Solved ⟨7,0x4430280c0a1907,3,0x1000101000000000000000000⟩ :=
  smaller 0x5463210 0x5643210 4 (by decide +kernel)
theorem n04854 : Solved ⟨7,0x4830280c0a1907,3,0x1000100000000000000000000⟩ :=
  overfull 3 (by decide +kernel)
theorem n04856 : Solved ⟨8,0x605030280c0a1907,2,0x0⟩ :=
  fork (s:=⟨8,0x605030280c0a1907,2,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n04855 : Solved ⟨7,0x5030280c0a1907,3,0x1000000000000000000000000⟩ :=
  fork (s:=⟨7,0x5030280c0a1907,3,0x1000000000000000000000000⟩) (includeChild 96 n04856 (noneLeft _)) (by decide +kernel)
theorem n04857 : Solved ⟨7,0x6030280c0a1907,3,0x0⟩ :=
  fork (s:=⟨7,0x6030280c0a1907,3,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n04850 : Solved ⟨6,0x30280c0a1907,4,0x1000101160000000000000000⟩ :=
  fork (s:=⟨6,0x30280c0a1907,4,0x1000101160000000000000000⟩) (includeChild 65 n04851 (includeChild 66 n04852 (includeChild 68 n04853 (includeChild 72 n04854 (includeChild 80 n04855 (includeChild 96 n04857 (noneLeft _))))))) (by decide +kernel)
theorem n04858 : Solved ⟨6,0x41280c0a1907,4,0x1000101140000000000000000⟩ :=
  smaller 0x453210 0x5643210 4 (by decide +kernel)
theorem n04859 : Solved ⟨6,0x42280c0a1907,4,0x1000101100000000000000000⟩ :=
  smaller 0x453210 0x5643210 4 (by decide +kernel)
theorem n04860 : Solved ⟨6,0x44280c0a1907,4,0x1000101000000000000000000⟩ :=
  smaller 0x453210 0x5643210 4 (by decide +kernel)
theorem n04861 : Solved ⟨6,0x48280c0a1907,4,0x1000100000000000000000000⟩ :=
  overfull 3 (by decide +kernel)
theorem n04863 : Solved ⟨7,0x6050280c0a1907,3,0x0⟩ :=
  fork (s:=⟨7,0x6050280c0a1907,3,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n04862 : Solved ⟨6,0x50280c0a1907,4,0x1000000000000000000000000⟩ :=
  fork (s:=⟨6,0x50280c0a1907,4,0x1000000000000000000000000⟩) (includeChild 96 n04863 (noneLeft _)) (by decide +kernel)
theorem n04864 : Solved ⟨6,0x60280c0a1907,4,0x0⟩ :=
  fork (s:=⟨6,0x60280c0a1907,4,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n04849 : Solved ⟨5,0x280c0a1907,5,0x1000101160001000000000000⟩ :=
  fork (s:=⟨5,0x280c0a1907,5,0x1000101160001000000000000⟩) (includeChild 48 n04850 (includeChild 65 n04858 (includeChild 66 n04859 (includeChild 68 n04860 (includeChild 72 n04861 (includeChild 80 n04862 (includeChild 96 n04864 (noneLeft _)))))))) (by decide +kernel)
theorem n04866 : Solved ⟨6,0x41300c0a1907,4,0x1000101140000000000000000⟩ :=
  smaller 0x453210 0x5643210 4 (by decide +kernel)
theorem n04867 : Solved ⟨6,0x42300c0a1907,4,0x1000101100000000000000000⟩ :=
  smaller 0x453210 0x5643210 4 (by decide +kernel)
theorem n04868 : Solved ⟨6,0x44300c0a1907,4,0x1000101000000000000000000⟩ :=
  smaller 0x453210 0x5643210 4 (by decide +kernel)
theorem n04869 : Solved ⟨6,0x48300c0a1907,4,0x1000100000000000000000000⟩ :=
  smaller 0x453210 0x5643210 4 (by decide +kernel)
theorem n04871 : Solved ⟨7,0x6050300c0a1907,3,0x0⟩ :=
  fork (s:=⟨7,0x6050300c0a1907,3,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n04870 : Solved ⟨6,0x50300c0a1907,4,0x1000000000000000000000000⟩ :=
  fork (s:=⟨6,0x50300c0a1907,4,0x1000000000000000000000000⟩) (includeChild 96 n04871 (noneLeft _)) (by decide +kernel)
theorem n04872 : Solved ⟨6,0x60300c0a1907,4,0x0⟩ :=
  fork (s:=⟨6,0x60300c0a1907,4,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n04865 : Solved ⟨5,0x300c0a1907,5,0x1000101160000000000000000⟩ :=
  fork (s:=⟨5,0x300c0a1907,5,0x1000101160000000000000000⟩) (includeChild 65 n04866 (includeChild 66 n04867 (includeChild 68 n04868 (includeChild 72 n04869 (includeChild 80 n04870 (includeChild 96 n04872 (noneLeft _))))))) (by decide +kernel)
theorem n04873 : Solved ⟨5,0x410c0a1907,5,0x1000101140000000000000000⟩ :=
  smaller 0x43210 0x5643210 4 (by decide +kernel)
theorem n04874 : Solved ⟨5,0x420c0a1907,5,0x1000101100000000000000000⟩ :=
  smaller 0x43210 0x5643210 4 (by decide +kernel)
theorem n04875 : Solved ⟨5,0x440c0a1907,5,0x1000101000000000000000000⟩ :=
  smaller 0x43210 0x5643210 4 (by decide +kernel)
theorem n04876 : Solved ⟨5,0x480c0a1907,5,0x1000100000000000000000000⟩ :=
  smaller 0x43210 0x5643210 4 (by decide +kernel)
theorem n04877 : Solved ⟨5,0x500c0a1907,5,0x1000000000000000000000000⟩ :=
  smaller 0x43210 0x5643210 4 (by decide +kernel)
theorem n04878 : Solved ⟨5,0x600c0a1907,5,0x0⟩ :=
  fork (s:=⟨5,0x600c0a1907,5,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n04879 : Solved ⟨4,0x120a1907,6,0x1000101160001011600100000⟩ :=
  smaller 0x3201 0x6521430 3 (by decide +kernel)
end Prism.Frontier
end

section
set_option genInjectivity false
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 16384
namespace Prism.Frontier
theorem n04885 : Solved ⟨9,0x3028242221140a1907,1,0x1000101160000000000000000⟩ :=
  overfull 5 (by decide +kernel)
theorem n04887 : Solved ⟨10,0x424128242221140a1907,0,0x1000101100000000000000000⟩ :=
  identify 153 0xfedcab9836725410 0x6423510 (by decide +kernel)
theorem n04888 : Solved ⟨10,0x444128242221140a1907,0,0x1000101000000000000000000⟩ :=
  identify 113 0xfedcab9832576410 0x6413520 (by decide +kernel)
theorem n04889 : Solved ⟨10,0x484128242221140a1907,0,0x1000100000000000000000000⟩ :=
  identify 71 0xfedcab9835267410 0x6412530 (by decide +kernel)
theorem n04890 : Solved ⟨10,0x504128242221140a1907,0,0x1000000000000000000000000⟩ :=
  identify 235 0xfecbad9827365410 0x6321450 (by decide +kernel)
theorem n04891 : Solved ⟨10,0x604128242221140a1907,0,0x0⟩ :=
  overfull 5 (by decide +kernel)
theorem n04886 : Solved ⟨9,0x4128242221140a1907,1,0x1000101140000000000000000⟩ :=
  fork (s:=⟨9,0x4128242221140a1907,1,0x1000101140000000000000000⟩) (includeChild 66 n04887 (includeChild 68 n04888 (includeChild 72 n04889 (includeChild 80 n04890 (includeChild 96 n04891 (noneLeft _)))))) (by decide +kernel)
theorem n04893 : Solved ⟨10,0x444228242221140a1907,0,0x1000101000000000000000000⟩ :=
  identify 180 0xfedcba8937245610 0x6430512 (by decide +kernel)
theorem n04894 : Solved ⟨10,0x484228242221140a1907,0,0x1000100000000000000000000⟩ :=
  identify 154 0xfedcba8936457210 0x6420513 (by decide +kernel)
theorem n04895 : Solved ⟨10,0x504228242221140a1907,0,0x1000000000000000000000000⟩ :=
  identify 241 0xfebcad9836724501 0x6230451 (by decide +kernel)
theorem n04896 : Solved ⟨10,0x604228242221140a1907,0,0x0⟩ :=
  overfull 5 (by decide +kernel)
theorem n04892 : Solved ⟨9,0x4228242221140a1907,1,0x1000101100000000000000000⟩ :=
  fork (s:=⟨9,0x4228242221140a1907,1,0x1000101100000000000000000⟩) (includeChild 68 n04893 (includeChild 72 n04894 (includeChild 80 n04895 (includeChild 96 n04896 (noneLeft _))))) (by decide +kernel)
theorem n04898 : Solved ⟨10,0x484428242221140a1907,0,0x1000100000000000000000000⟩ :=
  identify 114 0xfedcba8935246710 0x6410523 (by decide +kernel)
theorem n04899 : Solved ⟨10,0x504428242221140a1907,0,0x1000000000000000000000000⟩ :=
  identify 253 0xfebcad9825743601 0x6130452 (by decide +kernel)
theorem n04900 : Solved ⟨10,0x604428242221140a1907,0,0x0⟩ :=
  overfull 5 (by decide +kernel)
theorem n04897 : Solved ⟨9,0x4428242221140a1907,1,0x1000101000000000000000000⟩ :=
  fork (s:=⟨9,0x4428242221140a1907,1,0x1000101000000000000000000⟩) (includeChild 72 n04898 (includeChild 80 n04899 (includeChild 96 n04900 (noneLeft _)))) (by decide +kernel)
theorem n04902 : Solved ⟨10,0x504828242221140a1907,0,0x1000000000000000000000000⟩ :=
  identify 262 0xfebcad9852364701 0x6120453 (by decide +kernel)
theorem n04903 : Solved ⟨10,0x604828242221140a1907,0,0x0⟩ :=
  overfull 5 (by decide +kernel)
theorem n04901 : Solved ⟨9,0x4828242221140a1907,1,0x1000100000000000000000000⟩ :=
  fork (s:=⟨9,0x4828242221140a1907,1,0x1000100000000000000000000⟩) (includeChild 80 n04902 (includeChild 96 n04903 (noneLeft _))) (by decide +kernel)
theorem n04905 : Solved ⟨10,0x605028242221140a1907,0,0x0⟩ :=
  overfull 5 (by decide +kernel)
theorem n04904 : Solved ⟨9,0x5028242221140a1907,1,0x1000000000000000000000000⟩ :=
  fork (s:=⟨9,0x5028242221140a1907,1,0x1000000000000000000000000⟩) (includeChild 96 n04905 (noneLeft _)) (by decide +kernel)
theorem n04906 : Solved ⟨9,0x6028242221140a1907,1,0x0⟩ :=
  overfull 5 (by decide +kernel)
theorem n04884 : Solved ⟨8,0x28242221140a1907,2,0x1000101160001000000000000⟩ :=
  fork (s:=⟨8,0x28242221140a1907,2,0x1000101160001000000000000⟩) (includeChild 48 n04885 (includeChild 65 n04886 (includeChild 66 n04892 (includeChild 68 n04897 (includeChild 72 n04901 (includeChild 80 n04904 (includeChild 96 n04906 (noneLeft _)))))))) (by decide +kernel)
theorem n04907 : Solved ⟨8,0x30242221140a1907,2,0x1000101160000000000000000⟩ :=
  smaller 0x75642310 0x6534120 7 (by decide +kernel)
theorem n04910 : Solved ⟨10,0x444241242221140a1907,0,0x1000101000000000000000000⟩ :=
  identify 982 0xbadcef2365498710 0x3456210 (by decide +kernel)
theorem n04911 : Solved ⟨10,0x484241242221140a1907,0,0x1000100000000000000000000⟩ :=
  identify 619 0xdcfeab3987654210 0x4652310 (by decide +kernel)
theorem n04912 : Solved ⟨10,0x504241242221140a1907,0,0x1000000000000000000000000⟩ :=
  identify 428 0xcbfead2987654310 0x3652410 (by decide +kernel)
theorem n04913 : Solved ⟨10,0x604241242221140a1907,0,0x0⟩ :=
  identify 997 0xcbedfa2398765410 0x3462510 (by decide +kernel)
theorem n04909 : Solved ⟨9,0x4241242221140a1907,1,0x1000101100000000000000000⟩ :=
  fork (s:=⟨9,0x4241242221140a1907,1,0x1000101100000000000000000⟩) (includeChild 68 n04910 (includeChild 72 n04911 (includeChild 80 n04912 (includeChild 96 n04913 (noneLeft _))))) (by decide +kernel)
theorem n04914 : Solved ⟨9,0x4441242221140a1907,1,0x1000101000000000000000000⟩ :=
  smaller 0x875642310 0x6534120 8 (by decide +kernel)
theorem n04916 : Solved ⟨10,0x504841242221140a1907,0,0x1000000000000000000000000⟩ :=
  identify 305 0xefcdba6548972310 0x5634210 (by decide +kernel)
theorem n04917 : Solved ⟨10,0x604841242221140a1907,0,0x0⟩ :=
  identify 622 0xedfabc3897256410 0x4612350 (by decide +kernel)
theorem n04915 : Solved ⟨9,0x4841242221140a1907,1,0x1000100000000000000000000⟩ :=
  fork (s:=⟨9,0x4841242221140a1907,1,0x1000100000000000000000000⟩) (includeChild 80 n04916 (includeChild 96 n04917 (noneLeft _))) (by decide +kernel)
theorem n04918 : Solved ⟨9,0x5041242221140a1907,1,0x1000000000000000000000000⟩ :=
  smaller 0x875642310 0x6534120 8 (by decide +kernel)
theorem n04919 : Solved ⟨9,0x6041242221140a1907,1,0x0⟩ :=
  fork (s:=⟨9,0x6041242221140a1907,1,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n04908 : Solved ⟨8,0x41242221140a1907,2,0x1000101140000000000000000⟩ :=
  fork (s:=⟨8,0x41242221140a1907,2,0x1000101140000000000000000⟩) (includeChild 66 n04909 (includeChild 68 n04914 (includeChild 72 n04915 (includeChild 80 n04918 (includeChild 96 n04919 (noneLeft _)))))) (by decide +kernel)
theorem n04922 : Solved ⟨10,0x484442242221140a1907,0,0x1000100000000000000000000⟩ :=
  identify 811 0xdcefba3456978210 0x4563012 (by decide +kernel)
theorem n04923 : Solved ⟨10,0x504442242221140a1907,0,0x1000000000000000000000000⟩ :=
  smaller 0x9785642310 0x6534120 9 (by decide +kernel)
theorem n04924 : Solved ⟨10,0x604442242221140a1907,0,0x0⟩ :=
  identify 1100 0xedcbfa3297845610 0x4360512 (by decide +kernel)
theorem n04921 : Solved ⟨9,0x4442242221140a1907,1,0x1000101000000000000000000⟩ :=
  fork (s:=⟨9,0x4442242221140a1907,1,0x1000101000000000000000000⟩) (includeChild 72 n04922 (includeChild 80 n04923 (includeChild 96 n04924 (noneLeft _)))) (by decide +kernel)
theorem n04926 : Solved ⟨10,0x504842242221140a1907,0,0x1000000000000000000000000⟩ :=
  identify 306 0xfebacd8976453201 0x6520341 (by decide +kernel)
theorem n04927 : Solved ⟨10,0x604842242221140a1907,0,0x0⟩ :=
  identify 875 0xedfbac3897642510 0x4620351 (by decide +kernel)
theorem n04925 : Solved ⟨9,0x4842242221140a1907,1,0x1000100000000000000000000⟩ :=
  fork (s:=⟨9,0x4842242221140a1907,1,0x1000100000000000000000000⟩) (includeChild 80 n04926 (includeChild 96 n04927 (noneLeft _))) (by decide +kernel)
theorem n04929 : Solved ⟨10,0x605042242221140a1907,0,0x0⟩ :=
  identify 814 0xdcfbae2897364510 0x3620451 (by decide +kernel)
theorem n04928 : Solved ⟨9,0x5042242221140a1907,1,0x1000000000000000000000000⟩ :=
  fork (s:=⟨9,0x5042242221140a1907,1,0x1000000000000000000000000⟩) (includeChild 96 n04929 (noneLeft _)) (by decide +kernel)
theorem n04930 : Solved ⟨9,0x6042242221140a1907,1,0x0⟩ :=
  fork (s:=⟨9,0x6042242221140a1907,1,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n04920 : Solved ⟨8,0x42242221140a1907,2,0x1000101100000000000000000⟩ :=
  fork (s:=⟨8,0x42242221140a1907,2,0x1000101100000000000000000⟩) (includeChild 68 n04921 (includeChild 72 n04925 (includeChild 80 n04928 (includeChild 96 n04930 (noneLeft _))))) (by decide +kernel)
theorem n04931 : Solved ⟨8,0x44242221140a1907,2,0x1000101000000000000000000⟩ :=
  smaller 0x75642310 0x6534120 7 (by decide +kernel)
theorem n04934 : Solved ⟨10,0x605048242221140a1907,0,0x0⟩ :=
  identify 330 0xfcbade7893625401 0x6210345 (by decide +kernel)
theorem n04933 : Solved ⟨9,0x5048242221140a1907,1,0x1000000000000000000000000⟩ :=
  fork (s:=⟨9,0x5048242221140a1907,1,0x1000000000000000000000000⟩) (includeChild 96 n04934 (noneLeft _)) (by decide +kernel)
theorem n04935 : Solved ⟨9,0x6048242221140a1907,1,0x0⟩ :=
  fork (s:=⟨9,0x6048242221140a1907,1,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n04932 : Solved ⟨8,0x48242221140a1907,2,0x1000100000000000000000000⟩ :=
  fork (s:=⟨8,0x48242221140a1907,2,0x1000100000000000000000000⟩) (includeChild 80 n04933 (includeChild 96 n04935 (noneLeft _))) (by decide +kernel)
theorem n04936 : Solved ⟨8,0x50242221140a1907,2,0x1000000000000000000000000⟩ :=
  smaller 0x75642310 0x6534120 7 (by decide +kernel)
theorem n04937 : Solved ⟨8,0x60242221140a1907,2,0x0⟩ :=
  fork (s:=⟨8,0x60242221140a1907,2,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n04883 : Solved ⟨7,0x242221140a1907,3,0x1000101160001010000000000⟩ :=
  fork (s:=⟨7,0x242221140a1907,3,0x1000101160001010000000000⟩) (includeChild 40 n04884 (includeChild 48 n04907 (includeChild 65 n04908 (includeChild 66 n04920 (includeChild 68 n04931 (includeChild 72 n04932 (includeChild 80 n04936 (includeChild 96 n04937 (noneLeft _))))))))) (by decide +kernel)
theorem n04939 : Solved ⟨8,0x30282221140a1907,2,0x1000101160000000000000000⟩ :=
  smaller 0x57643201 0x6521430 6 (by decide +kernel)
theorem n04942 : Solved ⟨10,0x444241282221140a1907,0,0x1000101000000000000000000⟩ :=
  smaller 0x6549873210 0x5643210 6 (by decide +kernel)
theorem n04943 : Solved ⟨10,0x484241282221140a1907,0,0x1000100000000000000000000⟩ :=
  identify 956 0xbadcef3654987201 0x2456310 (by decide +kernel)
theorem n04944 : Solved ⟨10,0x504241282221140a1907,0,0x1000000000000000000000000⟩ :=
  identify 333 0xbafecd3987654201 0x2653410 (by decide +kernel)
theorem n04945 : Solved ⟨10,0x604241282221140a1907,0,0x0⟩ :=
  identify 958 0xbaedfc3987625401 0x2463510 (by decide +kernel)
theorem n04941 : Solved ⟨9,0x4241282221140a1907,1,0x1000101100000000000000000⟩ :=
  fork (s:=⟨9,0x4241282221140a1907,1,0x1000101100000000000000000⟩) (includeChild 68 n04942 (includeChild 72 n04943 (includeChild 80 n04944 (includeChild 96 n04945 (noneLeft _))))) (by decide +kernel)
theorem n04947 : Solved ⟨10,0x484441282221140a1907,0,0x1000100000000000000000000⟩ :=
  smaller 0x8975643201 0x6521430 8 (by decide +kernel)
theorem n04948 : Solved ⟨10,0x504441282221140a1907,0,0x1000000000000000000000000⟩ :=
  identify 301 0xefbdca6548973201 0x5624310 (by decide +kernel)
theorem n04949 : Solved ⟨10,0x604441282221140a1907,0,0x0⟩ :=
  identify 624 0xedfabc3897256410 0x4612350 (by decide +kernel)
theorem n04946 : Solved ⟨9,0x4441282221140a1907,1,0x1000101000000000000000000⟩ :=
  fork (s:=⟨9,0x4441282221140a1907,1,0x1000101000000000000000000⟩) (includeChild 72 n04947 (includeChild 80 n04948 (includeChild 96 n04949 (noneLeft _)))) (by decide +kernel)
theorem n04950 : Solved ⟨9,0x4841282221140a1907,1,0x1000100000000000000000000⟩ :=
  smaller 0x875643201 0x6521430 8 (by decide +kernel)
theorem n04951 : Solved ⟨9,0x5041282221140a1907,1,0x1000000000000000000000000⟩ :=
  smaller 0x875643201 0x6521430 8 (by decide +kernel)
theorem n04952 : Solved ⟨9,0x6041282221140a1907,1,0x0⟩ :=
  fork (s:=⟨9,0x6041282221140a1907,1,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n04940 : Solved ⟨8,0x41282221140a1907,2,0x1000101140000000000000000⟩ :=
  fork (s:=⟨8,0x41282221140a1907,2,0x1000101140000000000000000⟩) (includeChild 66 n04941 (includeChild 68 n04946 (includeChild 72 n04950 (includeChild 80 n04951 (includeChild 96 n04952 (noneLeft _)))))) (by decide +kernel)
theorem n04955 : Solved ⟨10,0x484442282221140a1907,0,0x1000100000000000000000000⟩ :=
  identify 620 0xdcefba3456879210 0x4562013 (by decide +kernel)
theorem n04956 : Solved ⟨10,0x504442282221140a1907,0,0x1000000000000000000000000⟩ :=
  identify 302 0xefbdca6458973201 0x5624301 (by decide +kernel)
theorem n04957 : Solved ⟨10,0x604442282221140a1907,0,0x0⟩ :=
  identify 878 0xedfbca3897624510 0x4623051 (by decide +kernel)
theorem n04954 : Solved ⟨9,0x4442282221140a1907,1,0x1000101000000000000000000⟩ :=
  fork (s:=⟨9,0x4442282221140a1907,1,0x1000101000000000000000000⟩) (includeChild 72 n04955 (includeChild 80 n04956 (includeChild 96 n04957 (noneLeft _)))) (by decide +kernel)
theorem n04959 : Solved ⟨10,0x504842282221140a1907,0,0x1000000000000000000000000⟩ :=
  smaller 0x7985643201 0x6521430 8 (by decide +kernel)
theorem n04960 : Solved ⟨10,0x604842282221140a1907,0,0x0⟩ :=
  identify 965 0xedcbfa3978456210 0x4260513 (by decide +kernel)
theorem n04958 : Solved ⟨9,0x4842282221140a1907,1,0x1000100000000000000000000⟩ :=
  fork (s:=⟨9,0x4842282221140a1907,1,0x1000100000000000000000000⟩) (includeChild 80 n04959 (includeChild 96 n04960 (noneLeft _))) (by decide +kernel)
theorem n04962 : Solved ⟨10,0x605042282221140a1907,0,0x0⟩ :=
  identify 626 0xcbfdea3897624501 0x2634051 (by decide +kernel)
theorem n04961 : Solved ⟨9,0x5042282221140a1907,1,0x1000000000000000000000000⟩ :=
  fork (s:=⟨9,0x5042282221140a1907,1,0x1000000000000000000000000⟩) (includeChild 96 n04962 (noneLeft _)) (by decide +kernel)
theorem n04963 : Solved ⟨9,0x6042282221140a1907,1,0x0⟩ :=
  fork (s:=⟨9,0x6042282221140a1907,1,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n04953 : Solved ⟨8,0x42282221140a1907,2,0x1000101100000000000000000⟩ :=
  fork (s:=⟨8,0x42282221140a1907,2,0x1000101100000000000000000⟩) (includeChild 68 n04954 (includeChild 72 n04958 (includeChild 80 n04961 (includeChild 96 n04963 (noneLeft _))))) (by decide +kernel)
theorem n04965 : Solved ⟨9,0x4844282221140a1907,1,0x1000100000000000000000000⟩ :=
  smaller 0x785643201 0x6521430 7 (by decide +kernel)
theorem n04967 : Solved ⟨10,0x605044282221140a1907,0,0x0⟩ :=
  identify 324 0xfdbace7892654310 0x6310245 (by decide +kernel)
theorem n04966 : Solved ⟨9,0x5044282221140a1907,1,0x1000000000000000000000000⟩ :=
  fork (s:=⟨9,0x5044282221140a1907,1,0x1000000000000000000000000⟩) (includeChild 96 n04967 (noneLeft _)) (by decide +kernel)
theorem n04968 : Solved ⟨9,0x6044282221140a1907,1,0x0⟩ :=
  fork (s:=⟨9,0x6044282221140a1907,1,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n04964 : Solved ⟨8,0x44282221140a1907,2,0x1000101000000000000000000⟩ :=
  fork (s:=⟨8,0x44282221140a1907,2,0x1000101000000000000000000⟩) (includeChild 72 n04965 (includeChild 80 n04966 (includeChild 96 n04968 (noneLeft _)))) (by decide +kernel)
theorem n04969 : Solved ⟨8,0x48282221140a1907,2,0x1000100000000000000000000⟩ :=
  smaller 0x75643201 0x6521430 7 (by decide +kernel)
theorem n04970 : Solved ⟨8,0x50282221140a1907,2,0x1000000000000000000000000⟩ :=
  smaller 0x75643201 0x6521430 7 (by decide +kernel)
theorem n04971 : Solved ⟨8,0x60282221140a1907,2,0x0⟩ :=
  fork (s:=⟨8,0x60282221140a1907,2,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n04938 : Solved ⟨7,0x282221140a1907,3,0x1000101160001000000000000⟩ :=
  fork (s:=⟨7,0x282221140a1907,3,0x1000101160001000000000000⟩) (includeChild 48 n04939 (includeChild 65 n04940 (includeChild 66 n04953 (includeChild 68 n04964 (includeChild 72 n04969 (includeChild 80 n04970 (includeChild 96 n04971 (noneLeft _)))))))) (by decide +kernel)
theorem n04975 : Solved ⟨10,0x444241302221140a1907,0,0x1000101000000000000000000⟩ :=
  smaller 0x6549873210 0x5643210 6 (by decide +kernel)
theorem n04976 : Solved ⟨10,0x484241302221140a1907,0,0x1000100000000000000000000⟩ :=
  smaller 0x6549873210 0x5643210 6 (by decide +kernel)
theorem n04977 : Solved ⟨10,0x504241302221140a1907,0,0x1000000000000000000000000⟩ :=
  identify 335 0xbadcfe3298765401 0x2365410 (by decide +kernel)
theorem n04978 : Solved ⟨10,0x604241302221140a1907,0,0x0⟩ :=
  identify 587 0xbadcfe3298765401 0x2364510 (by decide +kernel)
theorem n04974 : Solved ⟨9,0x4241302221140a1907,1,0x1000101100000000000000000⟩ :=
  fork (s:=⟨9,0x4241302221140a1907,1,0x1000101100000000000000000⟩) (includeChild 68 n04975 (includeChild 72 n04976 (includeChild 80 n04977 (includeChild 96 n04978 (noneLeft _))))) (by decide +kernel)
theorem n04980 : Solved ⟨10,0x484441302221140a1907,0,0x1000100000000000000000000⟩ :=
  identify 292 0xebcfda6548392701 0x5236410 (by decide +kernel)
theorem n04981 : Solved ⟨10,0x504441302221140a1907,0,0x1000000000000000000000000⟩ :=
  smaller 0x6549872310 0x5634120 6 (by decide +kernel)
theorem n04982 : Solved ⟨10,0x604441302221140a1907,0,0x0⟩ :=
  identify 633 0xdcfbae2897356410 0x3621450 (by decide +kernel)
theorem n04979 : Solved ⟨9,0x4441302221140a1907,1,0x1000101000000000000000000⟩ :=
  fork (s:=⟨9,0x4441302221140a1907,1,0x1000101000000000000000000⟩) (includeChild 72 n04980 (includeChild 80 n04981 (includeChild 96 n04982 (noneLeft _)))) (by decide +kernel)
theorem n04983 : Solved ⟨9,0x4841302221140a1907,1,0x1000100000000000000000000⟩ :=
  smaller 0x875642301 0x6512340 8 (by decide +kernel)
theorem n04984 : Solved ⟨9,0x5041302221140a1907,1,0x1000000000000000000000000⟩ :=
  smaller 0x875642301 0x6512340 8 (by decide +kernel)
theorem n04985 : Solved ⟨9,0x6041302221140a1907,1,0x0⟩ :=
  fork (s:=⟨9,0x6041302221140a1907,1,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n04973 : Solved ⟨8,0x41302221140a1907,2,0x1000101140000000000000000⟩ :=
  fork (s:=⟨8,0x41302221140a1907,2,0x1000101140000000000000000⟩) (includeChild 66 n04974 (includeChild 68 n04979 (includeChild 72 n04983 (includeChild 80 n04984 (includeChild 96 n04985 (noneLeft _)))))) (by decide +kernel)
theorem n04988 : Solved ⟨10,0x484442302221140a1907,0,0x1000100000000000000000000⟩ :=
  identify 293 0xebcfda6458392701 0x5236401 (by decide +kernel)
theorem n04989 : Solved ⟨10,0x504442302221140a1907,0,0x1000000000000000000000000⟩ :=
  identify 429 0xdcefba2456879310 0x3562014 (by decide +kernel)
theorem n04990 : Solved ⟨10,0x604442302221140a1907,0,0x0⟩ :=
  identify 818 0xdcfbea2897364510 0x3624051 (by decide +kernel)
theorem n04987 : Solved ⟨9,0x4442302221140a1907,1,0x1000101000000000000000000⟩ :=
  fork (s:=⟨9,0x4442302221140a1907,1,0x1000101000000000000000000⟩) (includeChild 72 n04988 (includeChild 80 n04989 (includeChild 96 n04990 (noneLeft _)))) (by decide +kernel)
theorem n04992 : Solved ⟨10,0x504842302221140a1907,0,0x1000000000000000000000000⟩ :=
  smaller 0x7895642301 0x6512340 8 (by decide +kernel)
theorem n04993 : Solved ⟨10,0x604842302221140a1907,0,0x0⟩ :=
  identify 636 0xcbfdea3897264501 0x2634051 (by decide +kernel)
theorem n04991 : Solved ⟨9,0x4842302221140a1907,1,0x1000100000000000000000000⟩ :=
  fork (s:=⟨9,0x4842302221140a1907,1,0x1000100000000000000000000⟩) (includeChild 80 n04992 (includeChild 96 n04993 (noneLeft _))) (by decide +kernel)
theorem n04995 : Solved ⟨10,0x605042302221140a1907,0,0x0⟩ :=
  identify 716 0xedcbfa2397845610 0x3260514 (by decide +kernel)
theorem n04994 : Solved ⟨9,0x5042302221140a1907,1,0x1000000000000000000000000⟩ :=
  fork (s:=⟨9,0x5042302221140a1907,1,0x1000000000000000000000000⟩) (includeChild 96 n04995 (noneLeft _)) (by decide +kernel)
theorem n04996 : Solved ⟨9,0x6042302221140a1907,1,0x0⟩ :=
  fork (s:=⟨9,0x6042302221140a1907,1,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n04986 : Solved ⟨8,0x42302221140a1907,2,0x1000101100000000000000000⟩ :=
  fork (s:=⟨8,0x42302221140a1907,2,0x1000101100000000000000000⟩) (includeChild 68 n04987 (includeChild 72 n04991 (includeChild 80 n04994 (includeChild 96 n04996 (noneLeft _))))) (by decide +kernel)
theorem n04999 : Solved ⟨10,0x504844302221140a1907,0,0x1000000000000000000000000⟩ :=
  smaller 0x7895642301 0x6512340 7 (by decide +kernel)
theorem n05000 : Solved ⟨10,0x604844302221140a1907,0,0x0⟩ :=
  identify 297 0xfebacd7893625410 0x6410235 (by decide +kernel)
theorem n04998 : Solved ⟨9,0x4844302221140a1907,1,0x1000100000000000000000000⟩ :=
  fork (s:=⟨9,0x4844302221140a1907,1,0x1000100000000000000000000⟩) (includeChild 80 n04999 (includeChild 96 n05000 (noneLeft _))) (by decide +kernel)
theorem n05001 : Solved ⟨9,0x5044302221140a1907,1,0x1000000000000000000000000⟩ :=
  smaller 0x785642301 0x6512340 7 (by decide +kernel)
theorem n05002 : Solved ⟨9,0x6044302221140a1907,1,0x0⟩ :=
  fork (s:=⟨9,0x6044302221140a1907,1,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n04997 : Solved ⟨8,0x44302221140a1907,2,0x1000101000000000000000000⟩ :=
  fork (s:=⟨8,0x44302221140a1907,2,0x1000101000000000000000000⟩) (includeChild 72 n04998 (includeChild 80 n05001 (includeChild 96 n05002 (noneLeft _)))) (by decide +kernel)
theorem n05003 : Solved ⟨8,0x48302221140a1907,2,0x1000100000000000000000000⟩ :=
  smaller 0x75642301 0x6512340 7 (by decide +kernel)
theorem n05004 : Solved ⟨8,0x50302221140a1907,2,0x1000000000000000000000000⟩ :=
  smaller 0x75642301 0x6512340 7 (by decide +kernel)
theorem n05005 : Solved ⟨8,0x60302221140a1907,2,0x0⟩ :=
  fork (s:=⟨8,0x60302221140a1907,2,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n04972 : Solved ⟨7,0x302221140a1907,3,0x1000101160000000000000000⟩ :=
  fork (s:=⟨7,0x302221140a1907,3,0x1000101160000000000000000⟩) (includeChild 65 n04973 (includeChild 66 n04986 (includeChild 68 n04997 (includeChild 72 n05003 (includeChild 80 n05004 (includeChild 96 n05005 (noneLeft _))))))) (by decide +kernel)
theorem n05008 : Solved ⟨9,0x4442412221140a1907,1,0x1000101000000000000000000⟩ :=
  smaller 0x548763210 0x5643210 6 (by decide +kernel)
theorem n05009 : Solved ⟨9,0x4842412221140a1907,1,0x1000100000000000000000000⟩ :=
  smaller 0x548763210 0x5643210 6 (by decide +kernel)
theorem n05010 : Solved ⟨9,0x5042412221140a1907,1,0x1000000000000000000000000⟩ :=
  smaller 0x548763210 0x5643210 6 (by decide +kernel)
theorem n05011 : Solved ⟨9,0x6042412221140a1907,1,0x0⟩ :=
  fork (s:=⟨9,0x6042412221140a1907,1,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n05007 : Solved ⟨8,0x42412221140a1907,2,0x1000101100000000000000000⟩ :=
  fork (s:=⟨8,0x42412221140a1907,2,0x1000101100000000000000000⟩) (includeChild 68 n05008 (includeChild 72 n05009 (includeChild 80 n05010 (includeChild 96 n05011 (noneLeft _))))) (by decide +kernel)
theorem n05013 : Solved ⟨9,0x4844412221140a1907,1,0x1000100000000000000000000⟩ :=
  smaller 0x548762310 0x5634120 6 (by decide +kernel)
theorem n05014 : Solved ⟨9,0x5044412221140a1907,1,0x1000000000000000000000000⟩ :=
  smaller 0x548762310 0x5634120 6 (by decide +kernel)
theorem n05015 : Solved ⟨9,0x6044412221140a1907,1,0x0⟩ :=
  fork (s:=⟨9,0x6044412221140a1907,1,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n05012 : Solved ⟨8,0x44412221140a1907,2,0x1000101000000000000000000⟩ :=
  fork (s:=⟨8,0x44412221140a1907,2,0x1000101000000000000000000⟩) (includeChild 72 n05013 (includeChild 80 n05014 (includeChild 96 n05015 (noneLeft _)))) (by decide +kernel)
theorem n05017 : Solved ⟨9,0x5048412221140a1907,1,0x1000000000000000000000000⟩ :=
  smaller 0x548763201 0x5621430 6 (by decide +kernel)
theorem n05018 : Solved ⟨9,0x6048412221140a1907,1,0x0⟩ :=
  fork (s:=⟨9,0x6048412221140a1907,1,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n05016 : Solved ⟨8,0x48412221140a1907,2,0x1000100000000000000000000⟩ :=
  fork (s:=⟨8,0x48412221140a1907,2,0x1000100000000000000000000⟩) (includeChild 80 n05017 (includeChild 96 n05018 (noneLeft _))) (by decide +kernel)
theorem n05020 : Solved ⟨9,0x6050412221140a1907,1,0x0⟩ :=
  fork (s:=⟨9,0x6050412221140a1907,1,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n05019 : Solved ⟨8,0x50412221140a1907,2,0x1000000000000000000000000⟩ :=
  fork (s:=⟨8,0x50412221140a1907,2,0x1000000000000000000000000⟩) (includeChild 96 n05020 (noneLeft _)) (by decide +kernel)
theorem n05021 : Solved ⟨8,0x60412221140a1907,2,0x0⟩ :=
  fork (s:=⟨8,0x60412221140a1907,2,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n05006 : Solved ⟨7,0x412221140a1907,3,0x1000101140000000000000000⟩ :=
  fork (s:=⟨7,0x412221140a1907,3,0x1000101140000000000000000⟩) (includeChild 66 n05007 (includeChild 68 n05012 (includeChild 72 n05016 (includeChild 80 n05019 (includeChild 96 n05021 (noneLeft _)))))) (by decide +kernel)
theorem n05025 : Solved ⟨10,0x504844422221140a1907,0,0x1000000000000000000000000⟩ :=
  identify 236 0xfebcda4537829601 0x5234061 (by decide +kernel)
theorem n05026 : Solved ⟨10,0x604844422221140a1907,0,0x0⟩ :=
  identify 874 0xedfbca3495782610 0x4523061 (by decide +kernel)
theorem n05024 : Solved ⟨9,0x4844422221140a1907,1,0x1000100000000000000000000⟩ :=
  fork (s:=⟨9,0x4844422221140a1907,1,0x1000100000000000000000000⟩) (includeChild 80 n05025 (includeChild 96 n05026 (noneLeft _))) (by decide +kernel)
theorem n05028 : Solved ⟨10,0x605044422221140a1907,0,0x0⟩ :=
  identify 812 0xdcfbea2495378610 0x3524061 (by decide +kernel)
theorem n05027 : Solved ⟨9,0x5044422221140a1907,1,0x1000000000000000000000000⟩ :=
  fork (s:=⟨9,0x5044422221140a1907,1,0x1000000000000000000000000⟩) (includeChild 96 n05028 (noneLeft _)) (by decide +kernel)
theorem n05029 : Solved ⟨9,0x6044422221140a1907,1,0x0⟩ :=
  fork (s:=⟨9,0x6044422221140a1907,1,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n05023 : Solved ⟨8,0x44422221140a1907,2,0x1000101000000000000000000⟩ :=
  fork (s:=⟨8,0x44422221140a1907,2,0x1000101000000000000000000⟩) (includeChild 72 n05024 (includeChild 80 n05027 (includeChild 96 n05029 (noneLeft _)))) (by decide +kernel)
theorem n05032 : Solved ⟨10,0x605048422221140a1907,0,0x0⟩ :=
  identify 623 0xcbfdea3495728601 0x2534061 (by decide +kernel)
theorem n05031 : Solved ⟨9,0x5048422221140a1907,1,0x1000000000000000000000000⟩ :=
  fork (s:=⟨9,0x5048422221140a1907,1,0x1000000000000000000000000⟩) (includeChild 96 n05032 (noneLeft _)) (by decide +kernel)
theorem n05033 : Solved ⟨9,0x6048422221140a1907,1,0x0⟩ :=
  fork (s:=⟨9,0x6048422221140a1907,1,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n05030 : Solved ⟨8,0x48422221140a1907,2,0x1000100000000000000000000⟩ :=
  fork (s:=⟨8,0x48422221140a1907,2,0x1000100000000000000000000⟩) (includeChild 80 n05031 (includeChild 96 n05033 (noneLeft _))) (by decide +kernel)
theorem n05035 : Solved ⟨9,0x6050422221140a1907,1,0x0⟩ :=
  fork (s:=⟨9,0x6050422221140a1907,1,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n05034 : Solved ⟨8,0x50422221140a1907,2,0x1000000000000000000000000⟩ :=
  fork (s:=⟨8,0x50422221140a1907,2,0x1000000000000000000000000⟩) (includeChild 96 n05035 (noneLeft _)) (by decide +kernel)
theorem n05036 : Solved ⟨8,0x60422221140a1907,2,0x0⟩ :=
  fork (s:=⟨8,0x60422221140a1907,2,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n05022 : Solved ⟨7,0x422221140a1907,3,0x1000101100000000000000000⟩ :=
  fork (s:=⟨7,0x422221140a1907,3,0x1000101100000000000000000⟩) (includeChild 68 n05023 (includeChild 72 n05030 (includeChild 80 n05034 (includeChild 96 n05036 (noneLeft _))))) (by decide +kernel)
theorem n05040 : Solved ⟨10,0x605048442221140a1907,0,0x0⟩ :=
  identify 296 0xfcdeba5493627801 0x5234106 (by decide +kernel)
theorem n05039 : Solved ⟨9,0x5048442221140a1907,1,0x1000000000000000000000000⟩ :=
  fork (s:=⟨9,0x5048442221140a1907,1,0x1000000000000000000000000⟩) (includeChild 96 n05040 (noneLeft _)) (by decide +kernel)
theorem n05041 : Solved ⟨9,0x6048442221140a1907,1,0x0⟩ :=
  fork (s:=⟨9,0x6048442221140a1907,1,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n05038 : Solved ⟨8,0x48442221140a1907,2,0x1000100000000000000000000⟩ :=
  fork (s:=⟨8,0x48442221140a1907,2,0x1000100000000000000000000⟩) (includeChild 80 n05039 (includeChild 96 n05041 (noneLeft _))) (by decide +kernel)
theorem n05043 : Solved ⟨9,0x6050442221140a1907,1,0x0⟩ :=
  fork (s:=⟨9,0x6050442221140a1907,1,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n05042 : Solved ⟨8,0x50442221140a1907,2,0x1000000000000000000000000⟩ :=
  fork (s:=⟨8,0x50442221140a1907,2,0x1000000000000000000000000⟩) (includeChild 96 n05043 (noneLeft _)) (by decide +kernel)
theorem n05044 : Solved ⟨8,0x60442221140a1907,2,0x0⟩ :=
  fork (s:=⟨8,0x60442221140a1907,2,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n05037 : Solved ⟨7,0x442221140a1907,3,0x1000101000000000000000000⟩ :=
  fork (s:=⟨7,0x442221140a1907,3,0x1000101000000000000000000⟩) (includeChild 72 n05038 (includeChild 80 n05042 (includeChild 96 n05044 (noneLeft _)))) (by decide +kernel)
theorem n05047 : Solved ⟨9,0x6050482221140a1907,1,0x0⟩ :=
  fork (s:=⟨9,0x6050482221140a1907,1,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n05046 : Solved ⟨8,0x50482221140a1907,2,0x1000000000000000000000000⟩ :=
  fork (s:=⟨8,0x50482221140a1907,2,0x1000000000000000000000000⟩) (includeChild 96 n05047 (noneLeft _)) (by decide +kernel)
theorem n05048 : Solved ⟨8,0x60482221140a1907,2,0x0⟩ :=
  fork (s:=⟨8,0x60482221140a1907,2,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n05045 : Solved ⟨7,0x482221140a1907,3,0x1000100000000000000000000⟩ :=
  fork (s:=⟨7,0x482221140a1907,3,0x1000100000000000000000000⟩) (includeChild 80 n05046 (includeChild 96 n05048 (noneLeft _))) (by decide +kernel)
theorem n05050 : Solved ⟨8,0x60502221140a1907,2,0x0⟩ :=
  fork (s:=⟨8,0x60502221140a1907,2,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n05049 : Solved ⟨7,0x502221140a1907,3,0x1000000000000000000000000⟩ :=
  fork (s:=⟨7,0x502221140a1907,3,0x1000000000000000000000000⟩) (includeChild 96 n05050 (noneLeft _)) (by decide +kernel)
theorem n05051 : Solved ⟨7,0x602221140a1907,3,0x0⟩ :=
  fork (s:=⟨7,0x602221140a1907,3,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n04882 : Solved ⟨6,0x2221140a1907,4,0x1000101160001011000000000⟩ :=
  fork (s:=⟨6,0x2221140a1907,4,0x1000101160001011000000000⟩) (includeChild 36 n04883 (includeChild 40 n04938 (includeChild 48 n04972 (includeChild 65 n05006 (includeChild 66 n05022 (includeChild 68 n05037 (includeChild 72 n05045 (includeChild 80 n05049 (includeChild 96 n05051 (noneLeft _)))))))))) (by decide +kernel)
theorem n05052 : Solved ⟨6,0x2421140a1907,4,0x1000101160001010000000000⟩ :=
  smaller 0x542310 0x6534120 5 (by decide +kernel)
theorem n05053 : Solved ⟨6,0x2821140a1907,4,0x1000101160001000000000000⟩ :=
  smaller 0x543201 0x6521430 5 (by decide +kernel)
theorem n05054 : Solved ⟨6,0x3021140a1907,4,0x1000101160000000000000000⟩ :=
  smaller 0x542310 0x6534120 5 (by decide +kernel)
theorem n05056 : Solved ⟨7,0x424121140a1907,3,0x1000101100000000000000000⟩ :=
  smaller 0x4653210 0x5643210 5 (by decide +kernel)
theorem n05057 : Solved ⟨7,0x444121140a1907,3,0x1000101000000000000000000⟩ :=
  smaller 0x4653210 0x5643210 5 (by decide +kernel)
theorem n05058 : Solved ⟨7,0x484121140a1907,3,0x1000100000000000000000000⟩ :=
  smaller 0x4653210 0x5643210 5 (by decide +kernel)
theorem n05059 : Solved ⟨7,0x504121140a1907,3,0x1000000000000000000000000⟩ :=
  smaller 0x4653210 0x5643210 5 (by decide +kernel)
theorem n05060 : Solved ⟨7,0x604121140a1907,3,0x0⟩ :=
  fork (s:=⟨7,0x604121140a1907,3,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n05055 : Solved ⟨6,0x4121140a1907,4,0x1000101140000000000000000⟩ :=
  fork (s:=⟨6,0x4121140a1907,4,0x1000101140000000000000000⟩) (includeChild 66 n05056 (includeChild 68 n05057 (includeChild 72 n05058 (includeChild 80 n05059 (includeChild 96 n05060 (noneLeft _)))))) (by decide +kernel)
theorem n05065 : Solved ⟨10,0x605048444221140a1907,0,0x0⟩ :=
  overfull 6 (by decide +kernel)
theorem n05064 : Solved ⟨9,0x5048444221140a1907,1,0x1000000000000000000000000⟩ :=
  fork (s:=⟨9,0x5048444221140a1907,1,0x1000000000000000000000000⟩) (includeChild 96 n05065 (noneLeft _)) (by decide +kernel)
theorem n05066 : Solved ⟨9,0x6048444221140a1907,1,0x0⟩ :=
  fork (s:=⟨9,0x6048444221140a1907,1,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n05063 : Solved ⟨8,0x48444221140a1907,2,0x1000100000000000000000000⟩ :=
  fork (s:=⟨8,0x48444221140a1907,2,0x1000100000000000000000000⟩) (includeChild 80 n05064 (includeChild 96 n05066 (noneLeft _))) (by decide +kernel)
theorem n05067 : Solved ⟨8,0x50444221140a1907,2,0x1000000000000000000000000⟩ :=
  smaller 0x75642310 0x6534120 7 (by decide +kernel)
theorem n05068 : Solved ⟨8,0x60444221140a1907,2,0x0⟩ :=
  fork (s:=⟨8,0x60444221140a1907,2,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n05062 : Solved ⟨7,0x444221140a1907,3,0x1000101000000000000000000⟩ :=
  fork (s:=⟨7,0x444221140a1907,3,0x1000101000000000000000000⟩) (includeChild 72 n05063 (includeChild 80 n05067 (includeChild 96 n05068 (noneLeft _)))) (by decide +kernel)
theorem n05070 : Solved ⟨8,0x50484221140a1907,2,0x1000000000000000000000000⟩ :=
  smaller 0x57643201 0x6521430 6 (by decide +kernel)
theorem n05071 : Solved ⟨8,0x60484221140a1907,2,0x0⟩ :=
  fork (s:=⟨8,0x60484221140a1907,2,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n05069 : Solved ⟨7,0x484221140a1907,3,0x1000100000000000000000000⟩ :=
  fork (s:=⟨7,0x484221140a1907,3,0x1000100000000000000000000⟩) (includeChild 80 n05070 (includeChild 96 n05071 (noneLeft _))) (by decide +kernel)
theorem n05073 : Solved ⟨8,0x60504221140a1907,2,0x0⟩ :=
  fork (s:=⟨8,0x60504221140a1907,2,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n05072 : Solved ⟨7,0x504221140a1907,3,0x1000000000000000000000000⟩ :=
  fork (s:=⟨7,0x504221140a1907,3,0x1000000000000000000000000⟩) (includeChild 96 n05073 (noneLeft _)) (by decide +kernel)
theorem n05074 : Solved ⟨7,0x604221140a1907,3,0x0⟩ :=
  fork (s:=⟨7,0x604221140a1907,3,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n05061 : Solved ⟨6,0x4221140a1907,4,0x1000101100000000000000000⟩ :=
  fork (s:=⟨6,0x4221140a1907,4,0x1000101100000000000000000⟩) (includeChild 68 n05062 (includeChild 72 n05069 (includeChild 80 n05072 (includeChild 96 n05074 (noneLeft _))))) (by decide +kernel)
theorem n05075 : Solved ⟨6,0x4421140a1907,4,0x1000101000000000000000000⟩ :=
  smaller 0x542310 0x6534120 5 (by decide +kernel)
theorem n05076 : Solved ⟨6,0x4821140a1907,4,0x1000100000000000000000000⟩ :=
  smaller 0x543201 0x6521430 5 (by decide +kernel)
theorem n05077 : Solved ⟨6,0x5021140a1907,4,0x1000000000000000000000000⟩ :=
  smaller 0x542310 0x6534120 5 (by decide +kernel)
theorem n05078 : Solved ⟨6,0x6021140a1907,4,0x0⟩ :=
  fork (s:=⟨6,0x6021140a1907,4,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n04881 : Solved ⟨5,0x21140a1907,5,0x1000101160001011400000000⟩ :=
  fork (s:=⟨5,0x21140a1907,5,0x1000101160001011400000000⟩) (includeChild 34 n04882 (includeChild 36 n05052 (includeChild 40 n05053 (includeChild 48 n05054 (includeChild 65 n05055 (includeChild 66 n05061 (includeChild 68 n05075 (includeChild 72 n05076 (includeChild 80 n05077 (includeChild 96 n05078 (noneLeft _))))))))))) (by decide +kernel)
theorem n05083 : Solved ⟨9,0x4130282422140a1907,1,0x1000101140000000000000000⟩ :=
  smaller 0x765483210 0x5643210 4 (by decide +kernel)
theorem n05085 : Solved ⟨10,0x444230282422140a1907,0,0x1000101000000000000000000⟩ :=
  identify 182 0xfebadc8973624510 0x6043512 (by decide +kernel)
theorem n05086 : Solved ⟨10,0x484230282422140a1907,0,0x1000100000000000000000000⟩ :=
  identify 165 0xfebadc8937546210 0x6042513 (by decide +kernel)
theorem n05087 : Solved ⟨10,0x504230282422140a1907,0,0x1000000000000000000000000⟩ :=
  identify 164 0xfebadc8962534710 0x6032514 (by decide +kernel)
theorem n05088 : Solved ⟨10,0x604230282422140a1907,0,0x0⟩ :=
  overfull 5 (by decide +kernel)
theorem n05084 : Solved ⟨9,0x4230282422140a1907,1,0x1000101100000000000000000⟩ :=
  fork (s:=⟨9,0x4230282422140a1907,1,0x1000101100000000000000000⟩) (includeChild 68 n05085 (includeChild 72 n05086 (includeChild 80 n05087 (includeChild 96 n05088 (noneLeft _))))) (by decide +kernel)
theorem n05089 : Solved ⟨9,0x4430282422140a1907,1,0x1000101000000000000000000⟩ :=
  smaller 0x867452310 0x6534120 8 (by decide +kernel)
theorem n05090 : Solved ⟨9,0x4830282422140a1907,1,0x1000100000000000000000000⟩ :=
  smaller 0x854763201 0x6521430 8 (by decide +kernel)
theorem n05091 : Solved ⟨9,0x5030282422140a1907,1,0x1000000000000000000000000⟩ :=
  smaller 0x867452310 0x6534120 8 (by decide +kernel)
theorem n05092 : Solved ⟨9,0x6030282422140a1907,1,0x0⟩ :=
  overfull 5 (by decide +kernel)
theorem n05082 : Solved ⟨8,0x30282422140a1907,2,0x1000101160000000000000000⟩ :=
  fork (s:=⟨8,0x30282422140a1907,2,0x1000101160000000000000000⟩) (includeChild 65 n05083 (includeChild 66 n05084 (includeChild 68 n05089 (includeChild 72 n05090 (includeChild 80 n05091 (includeChild 96 n05092 (noneLeft _))))))) (by decide +kernel)
theorem n05093 : Solved ⟨8,0x41282422140a1907,2,0x1000101140000000000000000⟩ :=
  smaller 0x65473210 0x5643210 4 (by decide +kernel)
theorem n05096 : Solved ⟨10,0x484442282422140a1907,0,0x1000100000000000000000000⟩ :=
  identify 991 0xdcbafe3789456210 0x4065123 (by decide +kernel)
theorem n05097 : Solved ⟨10,0x504442282422140a1907,0,0x1000000000000000000000000⟩ :=
  identify 842 0xbaefdc6459783210 0x564312 (by decide +kernel)
theorem n05098 : Solved ⟨10,0x604442282422140a1907,0,0x0⟩ :=
  identify 1102 0xedbafc3978624510 0x4063512 (by decide +kernel)
theorem n05095 : Solved ⟨9,0x4442282422140a1907,1,0x1000101000000000000000000⟩ :=
  fork (s:=⟨9,0x4442282422140a1907,1,0x1000101000000000000000000⟩) (includeChild 72 n05096 (includeChild 80 n05097 (includeChild 96 n05098 (noneLeft _)))) (by decide +kernel)
theorem n05100 : Solved ⟨10,0x504842282422140a1907,0,0x1000000000000000000000000⟩ :=
  identify 753 0xbaefdc5469783210 0x564213 (by decide +kernel)
theorem n05101 : Solved ⟨10,0x604842282422140a1907,0,0x0⟩ :=
  identify 1034 0xedbafc3978546210 0x4062513 (by decide +kernel)
theorem n05099 : Solved ⟨9,0x4842282422140a1907,1,0x1000100000000000000000000⟩ :=
  fork (s:=⟨9,0x4842282422140a1907,1,0x1000100000000000000000000⟩) (includeChild 80 n05100 (includeChild 96 n05101 (noneLeft _))) (by decide +kernel)
theorem n05103 : Solved ⟨10,0x605042282422140a1907,0,0x0⟩ :=
  identify 908 0xbafcde8973562401 0x623451 (by decide +kernel)
theorem n05102 : Solved ⟨9,0x5042282422140a1907,1,0x1000000000000000000000000⟩ :=
  fork (s:=⟨9,0x5042282422140a1907,1,0x1000000000000000000000000⟩) (includeChild 96 n05103 (noneLeft _)) (by decide +kernel)
theorem n05104 : Solved ⟨9,0x6042282422140a1907,1,0x0⟩ :=
  fork (s:=⟨9,0x6042282422140a1907,1,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n05094 : Solved ⟨8,0x42282422140a1907,2,0x1000101100000000000000000⟩ :=
  fork (s:=⟨8,0x42282422140a1907,2,0x1000101100000000000000000⟩) (includeChild 68 n05095 (includeChild 72 n05099 (includeChild 80 n05102 (includeChild 96 n05104 (noneLeft _))))) (by decide +kernel)
theorem n05107 : Solved ⟨10,0x504844282422140a1907,0,0x1000000000000000000000000⟩ :=
  identify 752 0xbaefdc4569783210 0x564123 (by decide +kernel)
theorem n05108 : Solved ⟨10,0x604844282422140a1907,0,0x0⟩ :=
  identify 1000 0xedbafc3978425610 0x4061523 (by decide +kernel)
theorem n05106 : Solved ⟨9,0x4844282422140a1907,1,0x1000100000000000000000000⟩ :=
  fork (s:=⟨9,0x4844282422140a1907,1,0x1000100000000000000000000⟩) (includeChild 80 n05107 (includeChild 96 n05108 (noneLeft _))) (by decide +kernel)
theorem n05110 : Solved ⟨10,0x605044282422140a1907,0,0x0⟩ :=
  identify 910 0xbafcde8972463501 0x613452 (by decide +kernel)
theorem n05109 : Solved ⟨9,0x5044282422140a1907,1,0x1000000000000000000000000⟩ :=
  fork (s:=⟨9,0x5044282422140a1907,1,0x1000000000000000000000000⟩) (includeChild 96 n05110 (noneLeft _)) (by decide +kernel)
theorem n05111 : Solved ⟨9,0x6044282422140a1907,1,0x0⟩ :=
  fork (s:=⟨9,0x6044282422140a1907,1,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n05105 : Solved ⟨8,0x44282422140a1907,2,0x1000101000000000000000000⟩ :=
  fork (s:=⟨8,0x44282422140a1907,2,0x1000101000000000000000000⟩) (includeChild 72 n05106 (includeChild 80 n05109 (includeChild 96 n05111 (noneLeft _)))) (by decide +kernel)
theorem n05114 : Solved ⟨10,0x605048282422140a1907,0,0x0⟩ :=
  identify 912 0xbafecd8973425610 0x641253 (by decide +kernel)
theorem n05113 : Solved ⟨9,0x5048282422140a1907,1,0x1000000000000000000000000⟩ :=
  fork (s:=⟨9,0x5048282422140a1907,1,0x1000000000000000000000000⟩) (includeChild 96 n05114 (noneLeft _)) (by decide +kernel)
theorem n05115 : Solved ⟨9,0x6048282422140a1907,1,0x0⟩ :=
  fork (s:=⟨9,0x6048282422140a1907,1,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n05112 : Solved ⟨8,0x48282422140a1907,2,0x1000100000000000000000000⟩ :=
  fork (s:=⟨8,0x48282422140a1907,2,0x1000100000000000000000000⟩) (includeChild 80 n05113 (includeChild 96 n05115 (noneLeft _))) (by decide +kernel)
theorem n05117 : Solved ⟨9,0x6050282422140a1907,1,0x0⟩ :=
  fork (s:=⟨9,0x6050282422140a1907,1,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n05116 : Solved ⟨8,0x50282422140a1907,2,0x1000000000000000000000000⟩ :=
  fork (s:=⟨8,0x50282422140a1907,2,0x1000000000000000000000000⟩) (includeChild 96 n05117 (noneLeft _)) (by decide +kernel)
theorem n05118 : Solved ⟨8,0x60282422140a1907,2,0x0⟩ :=
  fork (s:=⟨8,0x60282422140a1907,2,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n05081 : Solved ⟨7,0x282422140a1907,3,0x1000101160001000000000000⟩ :=
  fork (s:=⟨7,0x282422140a1907,3,0x1000101160001000000000000⟩) (includeChild 48 n05082 (includeChild 65 n05093 (includeChild 66 n05094 (includeChild 68 n05105 (includeChild 72 n05112 (includeChild 80 n05116 (includeChild 96 n05118 (noneLeft _)))))))) (by decide +kernel)
theorem n05119 : Solved ⟨7,0x302422140a1907,3,0x1000101160000000000000000⟩ :=
  smaller 0x6452310 0x6534120 6 (by decide +kernel)
theorem n05120 : Solved ⟨7,0x412422140a1907,3,0x1000101140000000000000000⟩ :=
  smaller 0x5463210 0x5643210 4 (by decide +kernel)
theorem n05123 : Solved ⟨9,0x4844422422140a1907,1,0x1000100000000000000000000⟩ :=
  smaller 0x548763210 0x5643210 6 (by decide +kernel)
theorem n05124 : Solved ⟨9,0x5044422422140a1907,1,0x1000000000000000000000000⟩ :=
  smaller 0x548763210 0x5643210 6 (by decide +kernel)
theorem n05125 : Solved ⟨9,0x6044422422140a1907,1,0x0⟩ :=
  fork (s:=⟨9,0x6044422422140a1907,1,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n05122 : Solved ⟨8,0x44422422140a1907,2,0x1000101000000000000000000⟩ :=
  fork (s:=⟨8,0x44422422140a1907,2,0x1000101000000000000000000⟩) (includeChild 72 n05123 (includeChild 80 n05124 (includeChild 96 n05125 (noneLeft _)))) (by decide +kernel)
theorem n05127 : Solved ⟨9,0x5048422422140a1907,1,0x1000000000000000000000000⟩ :=
  smaller 0x546873201 0x5621430 6 (by decide +kernel)
theorem n05128 : Solved ⟨9,0x6048422422140a1907,1,0x0⟩ :=
  fork (s:=⟨9,0x6048422422140a1907,1,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n05126 : Solved ⟨8,0x48422422140a1907,2,0x1000100000000000000000000⟩ :=
  fork (s:=⟨8,0x48422422140a1907,2,0x1000100000000000000000000⟩) (includeChild 80 n05127 (includeChild 96 n05128 (noneLeft _))) (by decide +kernel)
theorem n05130 : Solved ⟨9,0x6050422422140a1907,1,0x0⟩ :=
  fork (s:=⟨9,0x6050422422140a1907,1,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n05129 : Solved ⟨8,0x50422422140a1907,2,0x1000000000000000000000000⟩ :=
  fork (s:=⟨8,0x50422422140a1907,2,0x1000000000000000000000000⟩) (includeChild 96 n05130 (noneLeft _)) (by decide +kernel)
theorem n05131 : Solved ⟨8,0x60422422140a1907,2,0x0⟩ :=
  fork (s:=⟨8,0x60422422140a1907,2,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n05121 : Solved ⟨7,0x422422140a1907,3,0x1000101100000000000000000⟩ :=
  fork (s:=⟨7,0x422422140a1907,3,0x1000101100000000000000000⟩) (includeChild 68 n05122 (includeChild 72 n05126 (includeChild 80 n05129 (includeChild 96 n05131 (noneLeft _))))) (by decide +kernel)
theorem n05132 : Solved ⟨7,0x442422140a1907,3,0x1000101000000000000000000⟩ :=
  smaller 0x6452310 0x6534120 6 (by decide +kernel)
theorem n05135 : Solved ⟨9,0x6050482422140a1907,1,0x0⟩ :=
  fork (s:=⟨9,0x6050482422140a1907,1,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n05134 : Solved ⟨8,0x50482422140a1907,2,0x1000000000000000000000000⟩ :=
  fork (s:=⟨8,0x50482422140a1907,2,0x1000000000000000000000000⟩) (includeChild 96 n05135 (noneLeft _)) (by decide +kernel)
theorem n05136 : Solved ⟨8,0x60482422140a1907,2,0x0⟩ :=
  fork (s:=⟨8,0x60482422140a1907,2,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n05133 : Solved ⟨7,0x482422140a1907,3,0x1000100000000000000000000⟩ :=
  fork (s:=⟨7,0x482422140a1907,3,0x1000100000000000000000000⟩) (includeChild 80 n05134 (includeChild 96 n05136 (noneLeft _))) (by decide +kernel)
theorem n05137 : Solved ⟨7,0x502422140a1907,3,0x1000000000000000000000000⟩ :=
  smaller 0x6452310 0x6534120 6 (by decide +kernel)
theorem n05138 : Solved ⟨7,0x602422140a1907,3,0x0⟩ :=
  fork (s:=⟨7,0x602422140a1907,3,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n05080 : Solved ⟨6,0x2422140a1907,4,0x1000101160001010000000000⟩ :=
  fork (s:=⟨6,0x2422140a1907,4,0x1000101160001010000000000⟩) (includeChild 40 n05081 (includeChild 48 n05119 (includeChild 65 n05120 (includeChild 66 n05121 (includeChild 68 n05132 (includeChild 72 n05133 (includeChild 80 n05137 (includeChild 96 n05138 (noneLeft _))))))))) (by decide +kernel)
theorem n05140 : Solved ⟨7,0x302822140a1907,3,0x1000101160000000000000000⟩ :=
  smaller 0x4653201 0x6521430 5 (by decide +kernel)
theorem n05141 : Solved ⟨7,0x412822140a1907,3,0x1000101140000000000000000⟩ :=
  smaller 0x5463210 0x5643210 4 (by decide +kernel)
theorem n05143 : Solved ⟨8,0x44422822140a1907,2,0x1000101000000000000000000⟩ :=
  smaller 0x54763210 0x5643210 5 (by decide +kernel)
theorem n05145 : Solved ⟨9,0x5048422822140a1907,1,0x1000000000000000000000000⟩ :=
  smaller 0x548763210 0x5643210 6 (by decide +kernel)
theorem n05146 : Solved ⟨9,0x6048422822140a1907,1,0x0⟩ :=
  fork (s:=⟨9,0x6048422822140a1907,1,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n05144 : Solved ⟨8,0x48422822140a1907,2,0x1000100000000000000000000⟩ :=
  fork (s:=⟨8,0x48422822140a1907,2,0x1000100000000000000000000⟩) (includeChild 80 n05145 (includeChild 96 n05146 (noneLeft _))) (by decide +kernel)
theorem n05148 : Solved ⟨9,0x6050422822140a1907,1,0x0⟩ :=
  fork (s:=⟨9,0x6050422822140a1907,1,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n05147 : Solved ⟨8,0x50422822140a1907,2,0x1000000000000000000000000⟩ :=
  fork (s:=⟨8,0x50422822140a1907,2,0x1000000000000000000000000⟩) (includeChild 96 n05148 (noneLeft _)) (by decide +kernel)
theorem n05149 : Solved ⟨8,0x60422822140a1907,2,0x0⟩ :=
  fork (s:=⟨8,0x60422822140a1907,2,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n05142 : Solved ⟨7,0x422822140a1907,3,0x1000101100000000000000000⟩ :=
  fork (s:=⟨7,0x422822140a1907,3,0x1000101100000000000000000⟩) (includeChild 68 n05143 (includeChild 72 n05144 (includeChild 80 n05147 (includeChild 96 n05149 (noneLeft _))))) (by decide +kernel)
theorem n05151 : Solved ⟨8,0x48442822140a1907,2,0x1000100000000000000000000⟩ :=
  smaller 0x67453201 0x6521430 6 (by decide +kernel)
theorem n05153 : Solved ⟨9,0x6050442822140a1907,1,0x0⟩ :=
  fork (s:=⟨9,0x6050442822140a1907,1,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n05152 : Solved ⟨8,0x50442822140a1907,2,0x1000000000000000000000000⟩ :=
  fork (s:=⟨8,0x50442822140a1907,2,0x1000000000000000000000000⟩) (includeChild 96 n05153 (noneLeft _)) (by decide +kernel)
theorem n05154 : Solved ⟨8,0x60442822140a1907,2,0x0⟩ :=
  fork (s:=⟨8,0x60442822140a1907,2,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n05150 : Solved ⟨7,0x442822140a1907,3,0x1000101000000000000000000⟩ :=
  fork (s:=⟨7,0x442822140a1907,3,0x1000101000000000000000000⟩) (includeChild 72 n05151 (includeChild 80 n05152 (includeChild 96 n05154 (noneLeft _)))) (by decide +kernel)
theorem n05155 : Solved ⟨7,0x482822140a1907,3,0x1000100000000000000000000⟩ :=
  smaller 0x6453201 0x6521430 6 (by decide +kernel)
theorem n05156 : Solved ⟨7,0x502822140a1907,3,0x1000000000000000000000000⟩ :=
  smaller 0x6453201 0x6521430 6 (by decide +kernel)
theorem n05157 : Solved ⟨7,0x602822140a1907,3,0x0⟩ :=
  fork (s:=⟨7,0x602822140a1907,3,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n05139 : Solved ⟨6,0x2822140a1907,4,0x1000101160001000000000000⟩ :=
  fork (s:=⟨6,0x2822140a1907,4,0x1000101160001000000000000⟩) (includeChild 48 n05140 (includeChild 65 n05141 (includeChild 66 n05142 (includeChild 68 n05150 (includeChild 72 n05155 (includeChild 80 n05156 (includeChild 96 n05157 (noneLeft _)))))))) (by decide +kernel)
theorem n05159 : Solved ⟨7,0x413022140a1907,3,0x1000101140000000000000000⟩ :=
  smaller 0x5463210 0x5643210 4 (by decide +kernel)
theorem n05161 : Solved ⟨8,0x44423022140a1907,2,0x1000101000000000000000000⟩ :=
  smaller 0x54763210 0x5643210 5 (by decide +kernel)
theorem n05162 : Solved ⟨8,0x48423022140a1907,2,0x1000100000000000000000000⟩ :=
  smaller 0x54763210 0x5643210 5 (by decide +kernel)
theorem n05164 : Solved ⟨9,0x6050423022140a1907,1,0x0⟩ :=
  fork (s:=⟨9,0x6050423022140a1907,1,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n05163 : Solved ⟨8,0x50423022140a1907,2,0x1000000000000000000000000⟩ :=
  fork (s:=⟨8,0x50423022140a1907,2,0x1000000000000000000000000⟩) (includeChild 96 n05164 (noneLeft _)) (by decide +kernel)
theorem n05165 : Solved ⟨8,0x60423022140a1907,2,0x0⟩ :=
  fork (s:=⟨8,0x60423022140a1907,2,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n05160 : Solved ⟨7,0x423022140a1907,3,0x1000101100000000000000000⟩ :=
  fork (s:=⟨7,0x423022140a1907,3,0x1000101100000000000000000⟩) (includeChild 68 n05161 (includeChild 72 n05162 (includeChild 80 n05163 (includeChild 96 n05165 (noneLeft _))))) (by decide +kernel)
theorem n05168 : Solved ⟨9,0x5048443022140a1907,1,0x1000000000000000000000000⟩ :=
  smaller 0x547862310 0x5634120 5 (by decide +kernel)
theorem n05169 : Solved ⟨9,0x6048443022140a1907,1,0x0⟩ :=
  fork (s:=⟨9,0x6048443022140a1907,1,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n05167 : Solved ⟨8,0x48443022140a1907,2,0x1000100000000000000000000⟩ :=
  fork (s:=⟨8,0x48443022140a1907,2,0x1000100000000000000000000⟩) (includeChild 80 n05168 (includeChild 96 n05169 (noneLeft _))) (by decide +kernel)
theorem n05170 : Solved ⟨8,0x50443022140a1907,2,0x1000000000000000000000000⟩ :=
  smaller 0x54762310 0x5634120 5 (by decide +kernel)
theorem n05171 : Solved ⟨8,0x60443022140a1907,2,0x0⟩ :=
  fork (s:=⟨8,0x60443022140a1907,2,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n05166 : Solved ⟨7,0x443022140a1907,3,0x1000101000000000000000000⟩ :=
  fork (s:=⟨7,0x443022140a1907,3,0x1000101000000000000000000⟩) (includeChild 72 n05167 (includeChild 80 n05170 (includeChild 96 n05171 (noneLeft _)))) (by decide +kernel)
theorem n05172 : Solved ⟨7,0x483022140a1907,3,0x1000100000000000000000000⟩ :=
  smaller 0x6452301 0x6512340 6 (by decide +kernel)
theorem n05173 : Solved ⟨7,0x503022140a1907,3,0x1000000000000000000000000⟩ :=
  smaller 0x6452301 0x6512340 6 (by decide +kernel)
theorem n05174 : Solved ⟨7,0x603022140a1907,3,0x0⟩ :=
  fork (s:=⟨7,0x603022140a1907,3,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n05158 : Solved ⟨6,0x3022140a1907,4,0x1000101160000000000000000⟩ :=
  fork (s:=⟨6,0x3022140a1907,4,0x1000101160000000000000000⟩) (includeChild 65 n05159 (includeChild 66 n05160 (includeChild 68 n05166 (includeChild 72 n05172 (includeChild 80 n05173 (includeChild 96 n05174 (noneLeft _))))))) (by decide +kernel)
theorem n05175 : Solved ⟨6,0x4122140a1907,4,0x1000101140000000000000000⟩ :=
  smaller 0x453210 0x5643210 4 (by decide +kernel)
theorem n05177 : Solved ⟨7,0x444222140a1907,3,0x1000101000000000000000000⟩ :=
  smaller 0x4653210 0x5643210 5 (by decide +kernel)
theorem n05178 : Solved ⟨7,0x484222140a1907,3,0x1000100000000000000000000⟩ :=
  smaller 0x4653210 0x5643210 5 (by decide +kernel)
theorem n05179 : Solved ⟨7,0x504222140a1907,3,0x1000000000000000000000000⟩ :=
  smaller 0x4653210 0x5643210 5 (by decide +kernel)
theorem n05180 : Solved ⟨7,0x604222140a1907,3,0x0⟩ :=
  fork (s:=⟨7,0x604222140a1907,3,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n05176 : Solved ⟨6,0x4222140a1907,4,0x1000101100000000000000000⟩ :=
  fork (s:=⟨6,0x4222140a1907,4,0x1000101100000000000000000⟩) (includeChild 68 n05177 (includeChild 72 n05178 (includeChild 80 n05179 (includeChild 96 n05180 (noneLeft _))))) (by decide +kernel)
theorem n05182 : Solved ⟨7,0x484422140a1907,3,0x1000100000000000000000000⟩ :=
  smaller 0x4652310 0x5634120 5 (by decide +kernel)
theorem n05183 : Solved ⟨7,0x504422140a1907,3,0x1000000000000000000000000⟩ :=
  smaller 0x4652310 0x5634120 5 (by decide +kernel)
theorem n05184 : Solved ⟨7,0x604422140a1907,3,0x0⟩ :=
  fork (s:=⟨7,0x604422140a1907,3,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n05181 : Solved ⟨6,0x4422140a1907,4,0x1000101000000000000000000⟩ :=
  fork (s:=⟨6,0x4422140a1907,4,0x1000101000000000000000000⟩) (includeChild 72 n05182 (includeChild 80 n05183 (includeChild 96 n05184 (noneLeft _)))) (by decide +kernel)
theorem n05186 : Solved ⟨7,0x504822140a1907,3,0x1000000000000000000000000⟩ :=
  smaller 0x4653201 0x5621430 5 (by decide +kernel)
theorem n05187 : Solved ⟨7,0x604822140a1907,3,0x0⟩ :=
  fork (s:=⟨7,0x604822140a1907,3,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n05185 : Solved ⟨6,0x4822140a1907,4,0x1000100000000000000000000⟩ :=
  fork (s:=⟨6,0x4822140a1907,4,0x1000100000000000000000000⟩) (includeChild 80 n05186 (includeChild 96 n05187 (noneLeft _))) (by decide +kernel)
theorem n05189 : Solved ⟨7,0x605022140a1907,3,0x0⟩ :=
  fork (s:=⟨7,0x605022140a1907,3,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n05188 : Solved ⟨6,0x5022140a1907,4,0x1000000000000000000000000⟩ :=
  fork (s:=⟨6,0x5022140a1907,4,0x1000000000000000000000000⟩) (includeChild 96 n05189 (noneLeft _)) (by decide +kernel)
theorem n05190 : Solved ⟨6,0x6022140a1907,4,0x0⟩ :=
  fork (s:=⟨6,0x6022140a1907,4,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n05079 : Solved ⟨5,0x22140a1907,5,0x1000101160001011000000000⟩ :=
  fork (s:=⟨5,0x22140a1907,5,0x1000101160001011000000000⟩) (includeChild 36 n05080 (includeChild 40 n05139 (includeChild 48 n05158 (includeChild 65 n05175 (includeChild 66 n05176 (includeChild 68 n05181 (includeChild 72 n05185 (includeChild 80 n05188 (includeChild 96 n05190 (noneLeft _)))))))))) (by decide +kernel)
theorem n05191 : Solved ⟨5,0x24140a1907,5,0x1000101160001010000000000⟩ :=
  smaller 0x42310 0x6534120 4 (by decide +kernel)
theorem n05192 : Solved ⟨5,0x28140a1907,5,0x1000101160001000000000000⟩ :=
  smaller 0x43201 0x6521430 4 (by decide +kernel)
theorem n05193 : Solved ⟨5,0x30140a1907,5,0x1000101160000000000000000⟩ :=
  smaller 0x42310 0x6534120 4 (by decide +kernel)
theorem n05194 : Solved ⟨5,0x41140a1907,5,0x1000101140000000000000000⟩ :=
  smaller 0x43210 0x5643210 4 (by decide +kernel)
theorem n05195 : Solved ⟨5,0x42140a1907,5,0x1000101100000000000000000⟩ :=
  smaller 0x43210 0x5643210 4 (by decide +kernel)
theorem n05196 : Solved ⟨5,0x44140a1907,5,0x1000101000000000000000000⟩ :=
  smaller 0x43210 0x5643210 4 (by decide +kernel)
theorem n05197 : Solved ⟨5,0x48140a1907,5,0x1000100000000000000000000⟩ :=
  smaller 0x43210 0x5643210 4 (by decide +kernel)
theorem n05198 : Solved ⟨5,0x50140a1907,5,0x1000000000000000000000000⟩ :=
  smaller 0x43210 0x5643210 4 (by decide +kernel)
theorem n05199 : Solved ⟨5,0x60140a1907,5,0x0⟩ :=
  fork (s:=⟨5,0x60140a1907,5,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n04880 : Solved ⟨4,0x140a1907,6,0x1000101160001011600000000⟩ :=
  fork (s:=⟨4,0x140a1907,6,0x1000101160001011600000000⟩) (includeChild 33 n04881 (includeChild 34 n05079 (includeChild 36 n05191 (includeChild 40 n05192 (includeChild 48 n05193 (includeChild 65 n05194 (includeChild 66 n05195 (includeChild 68 n05196 (includeChild 72 n05197 (includeChild 80 n05198 (includeChild 96 n05199 (noneLeft _)))))))))))) (by decide +kernel)
end Prism.Frontier
end

section
set_option genInjectivity false
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 16384
namespace Prism.Frontier
theorem n05204 : Solved ⟨8,0x30282422210a1907,2,0x1000101160000000000000000⟩ :=
  overfull 5 (by decide +kernel)
theorem n05207 : Solved ⟨10,0x444241282422210a1907,0,0x1000101000000000000000000⟩ :=
  identify 695 0xedcfab9875624310 0x4623510 (by decide +kernel)
theorem n05208 : Solved ⟨10,0x484241282422210a1907,0,0x1000100000000000000000000⟩ :=
  identify 204 0xedcbaf5897463210 0x4265130 (by decide +kernel)
theorem n05209 : Solved ⟨10,0x504241282422210a1907,0,0x1000000000000000000000000⟩ :=
  identify 384 0xbaedfc5987624301 0x2463510 (by decide +kernel)
theorem n05210 : Solved ⟨10,0x604241282422210a1907,0,0x0⟩ :=
  overfull 5 (by decide +kernel)
theorem n05206 : Solved ⟨9,0x4241282422210a1907,1,0x1000101100000000000000000⟩ :=
  fork (s:=⟨9,0x4241282422210a1907,1,0x1000101100000000000000000⟩) (includeChild 68 n05207 (includeChild 72 n05208 (includeChild 80 n05209 (includeChild 96 n05210 (noneLeft _))))) (by decide +kernel)
theorem n05212 : Solved ⟨10,0x484441282422210a1907,0,0x1000100000000000000000000⟩ :=
  identify 198 0xedcfab8974256310 0x4612530 (by decide +kernel)
theorem n05213 : Solved ⟨10,0x504441282422210a1907,0,0x1000000000000000000000000⟩ :=
  identify 642 0xedabfc9248576310 0x4126350 (by decide +kernel)
theorem n05214 : Solved ⟨10,0x604441282422210a1907,0,0x0⟩ :=
  overfull 5 (by decide +kernel)
theorem n05211 : Solved ⟨9,0x4441282422210a1907,1,0x1000101000000000000000000⟩ :=
  fork (s:=⟨9,0x4441282422210a1907,1,0x1000101000000000000000000⟩) (includeChild 72 n05212 (includeChild 80 n05213 (includeChild 96 n05214 (noneLeft _)))) (by decide +kernel)
theorem n05216 : Solved ⟨10,0x504841282422210a1907,0,0x1000000000000000000000000⟩ :=
  identify 593 0xedcbaf9542876310 0x4216530 (by decide +kernel)
theorem n05217 : Solved ⟨10,0x604841282422210a1907,0,0x0⟩ :=
  overfull 5 (by decide +kernel)
theorem n05215 : Solved ⟨9,0x4841282422210a1907,1,0x1000100000000000000000000⟩ :=
  fork (s:=⟨9,0x4841282422210a1907,1,0x1000100000000000000000000⟩) (includeChild 80 n05216 (includeChild 96 n05217 (noneLeft _))) (by decide +kernel)
theorem n05219 : Solved ⟨10,0x605041282422210a1907,0,0x0⟩ :=
  overfull 5 (by decide +kernel)
theorem n05218 : Solved ⟨9,0x5041282422210a1907,1,0x1000000000000000000000000⟩ :=
  fork (s:=⟨9,0x5041282422210a1907,1,0x1000000000000000000000000⟩) (includeChild 96 n05219 (noneLeft _)) (by decide +kernel)
theorem n05220 : Solved ⟨9,0x6041282422210a1907,1,0x0⟩ :=
  overfull 5 (by decide +kernel)
theorem n05205 : Solved ⟨8,0x41282422210a1907,2,0x1000101140000000000000000⟩ :=
  fork (s:=⟨8,0x41282422210a1907,2,0x1000101140000000000000000⟩) (includeChild 66 n05206 (includeChild 68 n05211 (includeChild 72 n05215 (includeChild 80 n05218 (includeChild 96 n05220 (noneLeft _)))))) (by decide +kernel)
theorem n05223 : Solved ⟨10,0x484442282422210a1907,0,0x1000100000000000000000000⟩ :=
  identify 696 0xedcfba8795346210 0x4620513 (by decide +kernel)
theorem n05224 : Solved ⟨10,0x504442282422210a1907,0,0x1000000000000000000000000⟩ :=
  identify 879 0xedbfca9857623410 0x4263051 (by decide +kernel)
theorem n05225 : Solved ⟨10,0x604442282422210a1907,0,0x0⟩ :=
  overfull 5 (by decide +kernel)
theorem n05222 : Solved ⟨9,0x4442282422210a1907,1,0x1000101000000000000000000⟩ :=
  fork (s:=⟨9,0x4442282422210a1907,1,0x1000101000000000000000000⟩) (includeChild 72 n05223 (includeChild 80 n05224 (includeChild 96 n05225 (noneLeft _)))) (by decide +kernel)
theorem n05227 : Solved ⟨10,0x504842282422210a1907,0,0x1000000000000000000000000⟩ :=
  identify 729 0xcbedfa5987362401 0x2460351 (by decide +kernel)
theorem n05228 : Solved ⟨10,0x604842282422210a1907,0,0x0⟩ :=
  overfull 5 (by decide +kernel)
theorem n05226 : Solved ⟨9,0x4842282422210a1907,1,0x1000100000000000000000000⟩ :=
  fork (s:=⟨9,0x4842282422210a1907,1,0x1000100000000000000000000⟩) (includeChild 80 n05227 (includeChild 96 n05228 (noneLeft _))) (by decide +kernel)
theorem n05230 : Solved ⟨10,0x605042282422210a1907,0,0x0⟩ :=
  overfull 5 (by decide +kernel)
theorem n05229 : Solved ⟨9,0x5042282422210a1907,1,0x1000000000000000000000000⟩ :=
  fork (s:=⟨9,0x5042282422210a1907,1,0x1000000000000000000000000⟩) (includeChild 96 n05230 (noneLeft _)) (by decide +kernel)
theorem n05231 : Solved ⟨9,0x6042282422210a1907,1,0x0⟩ :=
  overfull 5 (by decide +kernel)
theorem n05221 : Solved ⟨8,0x42282422210a1907,2,0x1000101100000000000000000⟩ :=
  fork (s:=⟨8,0x42282422210a1907,2,0x1000101100000000000000000⟩) (includeChild 68 n05222 (includeChild 72 n05226 (includeChild 80 n05229 (includeChild 96 n05231 (noneLeft _))))) (by decide +kernel)
theorem n05234 : Solved ⟨10,0x504844282422210a1907,0,0x1000000000000000000000000⟩ :=
  identify 653 0xedbcfa9427583610 0x4126053 (by decide +kernel)
theorem n05235 : Solved ⟨10,0x604844282422210a1907,0,0x0⟩ :=
  overfull 5 (by decide +kernel)
theorem n05233 : Solved ⟨9,0x4844282422210a1907,1,0x1000100000000000000000000⟩ :=
  fork (s:=⟨9,0x4844282422210a1907,1,0x1000100000000000000000000⟩) (includeChild 80 n05234 (includeChild 96 n05235 (noneLeft _))) (by decide +kernel)
theorem n05237 : Solved ⟨10,0x605044282422210a1907,0,0x0⟩ :=
  overfull 5 (by decide +kernel)
theorem n05236 : Solved ⟨9,0x5044282422210a1907,1,0x1000000000000000000000000⟩ :=
  fork (s:=⟨9,0x5044282422210a1907,1,0x1000000000000000000000000⟩) (includeChild 96 n05237 (noneLeft _)) (by decide +kernel)
theorem n05238 : Solved ⟨9,0x6044282422210a1907,1,0x0⟩ :=
  overfull 5 (by decide +kernel)
theorem n05232 : Solved ⟨8,0x44282422210a1907,2,0x1000101000000000000000000⟩ :=
  fork (s:=⟨8,0x44282422210a1907,2,0x1000101000000000000000000⟩) (includeChild 72 n05233 (includeChild 80 n05236 (includeChild 96 n05238 (noneLeft _)))) (by decide +kernel)
theorem n05241 : Solved ⟨10,0x605048282422210a1907,0,0x0⟩ :=
  overfull 5 (by decide +kernel)
theorem n05240 : Solved ⟨9,0x5048282422210a1907,1,0x1000000000000000000000000⟩ :=
  fork (s:=⟨9,0x5048282422210a1907,1,0x1000000000000000000000000⟩) (includeChild 96 n05241 (noneLeft _)) (by decide +kernel)
theorem n05242 : Solved ⟨9,0x6048282422210a1907,1,0x0⟩ :=
  overfull 5 (by decide +kernel)
theorem n05239 : Solved ⟨8,0x48282422210a1907,2,0x1000100000000000000000000⟩ :=
  fork (s:=⟨8,0x48282422210a1907,2,0x1000100000000000000000000⟩) (includeChild 80 n05240 (includeChild 96 n05242 (noneLeft _))) (by decide +kernel)
theorem n05244 : Solved ⟨9,0x6050282422210a1907,1,0x0⟩ :=
  overfull 5 (by decide +kernel)
theorem n05243 : Solved ⟨8,0x50282422210a1907,2,0x1000000000000000000000000⟩ :=
  fork (s:=⟨8,0x50282422210a1907,2,0x1000000000000000000000000⟩) (includeChild 96 n05244 (noneLeft _)) (by decide +kernel)
theorem n05245 : Solved ⟨8,0x60282422210a1907,2,0x0⟩ :=
  overfull 5 (by decide +kernel)
theorem n05203 : Solved ⟨7,0x282422210a1907,3,0x1000101160001000000000000⟩ :=
  fork (s:=⟨7,0x282422210a1907,3,0x1000101160001000000000000⟩) (includeChild 48 n05204 (includeChild 65 n05205 (includeChild 66 n05221 (includeChild 68 n05232 (includeChild 72 n05239 (includeChild 80 n05243 (includeChild 96 n05245 (noneLeft _)))))))) (by decide +kernel)
theorem n05249 : Solved ⟨10,0x444241302422210a1907,0,0x1000101000000000000000000⟩ :=
  identify 984 0xcbedfa2698754310 0x3462510 (by decide +kernel)
theorem n05250 : Solved ⟨10,0x484241302422210a1907,0,0x1000100000000000000000000⟩ :=
  identify 366 0xbaedfc5698724301 0x2463510 (by decide +kernel)
theorem n05251 : Solved ⟨10,0x504241302422210a1907,0,0x1000000000000000000000000⟩ :=
  identify 359 0xbadcfe5298764301 0x2364510 (by decide +kernel)
theorem n05252 : Solved ⟨10,0x604241302422210a1907,0,0x0⟩ :=
  overfull 5 (by decide +kernel)
theorem n05248 : Solved ⟨9,0x4241302422210a1907,1,0x1000101100000000000000000⟩ :=
  fork (s:=⟨9,0x4241302422210a1907,1,0x1000101100000000000000000⟩) (includeChild 68 n05249 (includeChild 72 n05250 (includeChild 80 n05251 (includeChild 96 n05252 (noneLeft _))))) (by decide +kernel)
theorem n05254 : Solved ⟨10,0x484441302422210a1907,0,0x1000100000000000000000000⟩ :=
  identify 443 0xedfabc6897245310 0x4612350 (by decide +kernel)
theorem n05255 : Solved ⟨10,0x504441302422210a1907,0,0x1000000000000000000000000⟩ :=
  identify 638 0xdcfbae2897546310 0x3621450 (by decide +kernel)
theorem n05256 : Solved ⟨10,0x604441302422210a1907,0,0x0⟩ :=
  overfull 5 (by decide +kernel)
theorem n05253 : Solved ⟨9,0x4441302422210a1907,1,0x1000101000000000000000000⟩ :=
  fork (s:=⟨9,0x4441302422210a1907,1,0x1000101000000000000000000⟩) (includeChild 72 n05254 (includeChild 80 n05255 (includeChild 96 n05256 (noneLeft _)))) (by decide +kernel)
theorem n05258 : Solved ⟨10,0x504841302422210a1907,0,0x1000000000000000000000000⟩ :=
  identify 473 0xcbfeda5987624301 0x2643150 (by decide +kernel)
theorem n05259 : Solved ⟨10,0x604841302422210a1907,0,0x0⟩ :=
  overfull 5 (by decide +kernel)
theorem n05257 : Solved ⟨9,0x4841302422210a1907,1,0x1000100000000000000000000⟩ :=
  fork (s:=⟨9,0x4841302422210a1907,1,0x1000100000000000000000000⟩) (includeChild 80 n05258 (includeChild 96 n05259 (noneLeft _))) (by decide +kernel)
theorem n05261 : Solved ⟨10,0x605041302422210a1907,0,0x0⟩ :=
  overfull 5 (by decide +kernel)
theorem n05260 : Solved ⟨9,0x5041302422210a1907,1,0x1000000000000000000000000⟩ :=
  fork (s:=⟨9,0x5041302422210a1907,1,0x1000000000000000000000000⟩) (includeChild 96 n05261 (noneLeft _)) (by decide +kernel)
theorem n05262 : Solved ⟨9,0x6041302422210a1907,1,0x0⟩ :=
  overfull 5 (by decide +kernel)
theorem n05247 : Solved ⟨8,0x41302422210a1907,2,0x1000101140000000000000000⟩ :=
  fork (s:=⟨8,0x41302422210a1907,2,0x1000101140000000000000000⟩) (includeChild 66 n05248 (includeChild 68 n05253 (includeChild 72 n05257 (includeChild 80 n05260 (includeChild 96 n05262 (noneLeft _)))))) (by decide +kernel)
theorem n05265 : Solved ⟨10,0x484442302422210a1907,0,0x1000100000000000000000000⟩ :=
  identify 824 0xedfbac6897532410 0x4620315 (by decide +kernel)
theorem n05266 : Solved ⟨10,0x504442302422210a1907,0,0x1000000000000000000000000⟩ :=
  identify 820 0xdcfbae2897536410 0x3620451 (by decide +kernel)
theorem n05267 : Solved ⟨10,0x604442302422210a1907,0,0x0⟩ :=
  overfull 5 (by decide +kernel)
theorem n05264 : Solved ⟨9,0x4442302422210a1907,1,0x1000101000000000000000000⟩ :=
  fork (s:=⟨9,0x4442302422210a1907,1,0x1000101000000000000000000⟩) (includeChild 72 n05265 (includeChild 80 n05266 (includeChild 96 n05267 (noneLeft _)))) (by decide +kernel)
theorem n05269 : Solved ⟨10,0x504842302422210a1907,0,0x1000000000000000000000000⟩ :=
  identify 475 0xcbfdea5897263401 0x2634051 (by decide +kernel)
theorem n05270 : Solved ⟨10,0x604842302422210a1907,0,0x0⟩ :=
  overfull 5 (by decide +kernel)
theorem n05268 : Solved ⟨9,0x4842302422210a1907,1,0x1000100000000000000000000⟩ :=
  fork (s:=⟨9,0x4842302422210a1907,1,0x1000100000000000000000000⟩) (includeChild 80 n05269 (includeChild 96 n05270 (noneLeft _))) (by decide +kernel)
theorem n05272 : Solved ⟨10,0x605042302422210a1907,0,0x0⟩ :=
  overfull 5 (by decide +kernel)
theorem n05271 : Solved ⟨9,0x5042302422210a1907,1,0x1000000000000000000000000⟩ :=
  fork (s:=⟨9,0x5042302422210a1907,1,0x1000000000000000000000000⟩) (includeChild 96 n05272 (noneLeft _)) (by decide +kernel)
theorem n05273 : Solved ⟨9,0x6042302422210a1907,1,0x0⟩ :=
  overfull 5 (by decide +kernel)
theorem n05263 : Solved ⟨8,0x42302422210a1907,2,0x1000101100000000000000000⟩ :=
  fork (s:=⟨8,0x42302422210a1907,2,0x1000101100000000000000000⟩) (includeChild 68 n05264 (includeChild 72 n05268 (includeChild 80 n05271 (includeChild 96 n05273 (noneLeft _))))) (by decide +kernel)
theorem n05276 : Solved ⟨10,0x504844302422210a1907,0,0x1000000000000000000000000⟩ :=
  identify 611 0xfbaedc9872436501 0x6104325 (by decide +kernel)
theorem n05277 : Solved ⟨10,0x604844302422210a1907,0,0x0⟩ :=
  overfull 5 (by decide +kernel)
theorem n05275 : Solved ⟨9,0x4844302422210a1907,1,0x1000100000000000000000000⟩ :=
  fork (s:=⟨9,0x4844302422210a1907,1,0x1000100000000000000000000⟩) (includeChild 80 n05276 (includeChild 96 n05277 (noneLeft _))) (by decide +kernel)
theorem n05279 : Solved ⟨10,0x605044302422210a1907,0,0x0⟩ :=
  overfull 5 (by decide +kernel)
theorem n05278 : Solved ⟨9,0x5044302422210a1907,1,0x1000000000000000000000000⟩ :=
  fork (s:=⟨9,0x5044302422210a1907,1,0x1000000000000000000000000⟩) (includeChild 96 n05279 (noneLeft _)) (by decide +kernel)
theorem n05280 : Solved ⟨9,0x6044302422210a1907,1,0x0⟩ :=
  overfull 5 (by decide +kernel)
theorem n05274 : Solved ⟨8,0x44302422210a1907,2,0x1000101000000000000000000⟩ :=
  fork (s:=⟨8,0x44302422210a1907,2,0x1000101000000000000000000⟩) (includeChild 72 n05275 (includeChild 80 n05278 (includeChild 96 n05280 (noneLeft _)))) (by decide +kernel)
theorem n05283 : Solved ⟨10,0x605048302422210a1907,0,0x0⟩ :=
  overfull 5 (by decide +kernel)
theorem n05282 : Solved ⟨9,0x5048302422210a1907,1,0x1000000000000000000000000⟩ :=
  fork (s:=⟨9,0x5048302422210a1907,1,0x1000000000000000000000000⟩) (includeChild 96 n05283 (noneLeft _)) (by decide +kernel)
theorem n05284 : Solved ⟨9,0x6048302422210a1907,1,0x0⟩ :=
  overfull 5 (by decide +kernel)
theorem n05281 : Solved ⟨8,0x48302422210a1907,2,0x1000100000000000000000000⟩ :=
  fork (s:=⟨8,0x48302422210a1907,2,0x1000100000000000000000000⟩) (includeChild 80 n05282 (includeChild 96 n05284 (noneLeft _))) (by decide +kernel)
theorem n05286 : Solved ⟨9,0x6050302422210a1907,1,0x0⟩ :=
  overfull 5 (by decide +kernel)
theorem n05285 : Solved ⟨8,0x50302422210a1907,2,0x1000000000000000000000000⟩ :=
  fork (s:=⟨8,0x50302422210a1907,2,0x1000000000000000000000000⟩) (includeChild 96 n05286 (noneLeft _)) (by decide +kernel)
theorem n05287 : Solved ⟨8,0x60302422210a1907,2,0x0⟩ :=
  overfull 5 (by decide +kernel)
theorem n05246 : Solved ⟨7,0x302422210a1907,3,0x1000101160000000000000000⟩ :=
  fork (s:=⟨7,0x302422210a1907,3,0x1000101160000000000000000⟩) (includeChild 65 n05247 (includeChild 66 n05263 (includeChild 68 n05274 (includeChild 72 n05281 (includeChild 80 n05285 (includeChild 96 n05287 (noneLeft _))))))) (by decide +kernel)
theorem n05291 : Solved ⟨10,0x484442412422210a1907,0,0x1000100000000000000000000⟩ :=
  smaller 0x5439876210 0x5643210 6 (by decide +kernel)
theorem n05292 : Solved ⟨10,0x504442412422210a1907,0,0x1000000000000000000000000⟩ :=
  smaller 0x5439876210 0x5643210 6 (by decide +kernel)
theorem n05293 : Solved ⟨10,0x604442412422210a1907,0,0x0⟩ :=
  identify 973 0xfedcba2589437610 0x4325610 (by decide +kernel)
theorem n05290 : Solved ⟨9,0x4442412422210a1907,1,0x1000101000000000000000000⟩ :=
  fork (s:=⟨9,0x4442412422210a1907,1,0x1000101000000000000000000⟩) (includeChild 72 n05291 (includeChild 80 n05292 (includeChild 96 n05293 (noneLeft _)))) (by decide +kernel)
theorem n05295 : Solved ⟨10,0x504842412422210a1907,0,0x1000000000000000000000000⟩ :=
  smaller 0x5437986201 0x5621430 6 (by decide +kernel)
theorem n05296 : Solved ⟨10,0x604842412422210a1907,0,0x0⟩ :=
  identify 891 0xfedbac5829764310 0x4236510 (by decide +kernel)
theorem n05294 : Solved ⟨9,0x4842412422210a1907,1,0x1000100000000000000000000⟩ :=
  fork (s:=⟨9,0x4842412422210a1907,1,0x1000100000000000000000000⟩) (includeChild 80 n05295 (includeChild 96 n05296 (noneLeft _))) (by decide +kernel)
theorem n05298 : Solved ⟨10,0x605042412422210a1907,0,0x0⟩ :=
  identify 393 0xbadcfe5289764301 0x2346510 (by decide +kernel)
theorem n05297 : Solved ⟨9,0x5042412422210a1907,1,0x1000000000000000000000000⟩ :=
  fork (s:=⟨9,0x5042412422210a1907,1,0x1000000000000000000000000⟩) (includeChild 96 n05298 (noneLeft _)) (by decide +kernel)
theorem n05299 : Solved ⟨9,0x6042412422210a1907,1,0x0⟩ :=
  fork (s:=⟨9,0x6042412422210a1907,1,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n05289 : Solved ⟨8,0x42412422210a1907,2,0x1000101100000000000000000⟩ :=
  fork (s:=⟨8,0x42412422210a1907,2,0x1000101100000000000000000⟩) (includeChild 68 n05290 (includeChild 72 n05294 (includeChild 80 n05297 (includeChild 96 n05299 (noneLeft _))))) (by decide +kernel)
theorem n05302 : Solved ⟨10,0x504844412422210a1907,0,0x1000000000000000000000000⟩ :=
  smaller 0x5437986201 0x5621430 6 (by decide +kernel)
theorem n05303 : Solved ⟨10,0x604844412422210a1907,0,0x0⟩ :=
  identify 701 0xfedbac7524896310 0x4213650 (by decide +kernel)
theorem n05301 : Solved ⟨9,0x4844412422210a1907,1,0x1000100000000000000000000⟩ :=
  fork (s:=⟨9,0x4844412422210a1907,1,0x1000100000000000000000000⟩) (includeChild 80 n05302 (includeChild 96 n05303 (noneLeft _))) (by decide +kernel)
theorem n05305 : Solved ⟨10,0x605044412422210a1907,0,0x0⟩ :=
  identify 998 0xfedcba8257493610 0x4321560 (by decide +kernel)
theorem n05304 : Solved ⟨9,0x5044412422210a1907,1,0x1000000000000000000000000⟩ :=
  fork (s:=⟨9,0x5044412422210a1907,1,0x1000000000000000000000000⟩) (includeChild 96 n05305 (noneLeft _)) (by decide +kernel)
theorem n05306 : Solved ⟨9,0x6044412422210a1907,1,0x0⟩ :=
  fork (s:=⟨9,0x6044412422210a1907,1,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n05300 : Solved ⟨8,0x44412422210a1907,2,0x1000101000000000000000000⟩ :=
  fork (s:=⟨8,0x44412422210a1907,2,0x1000101000000000000000000⟩) (includeChild 72 n05301 (includeChild 80 n05304 (includeChild 96 n05306 (noneLeft _)))) (by decide +kernel)
theorem n05309 : Solved ⟨10,0x605048412422210a1907,0,0x0⟩ :=
  identify 734 0xcbfeda5827496301 0x2431650 (by decide +kernel)
theorem n05308 : Solved ⟨9,0x5048412422210a1907,1,0x1000000000000000000000000⟩ :=
  fork (s:=⟨9,0x5048412422210a1907,1,0x1000000000000000000000000⟩) (includeChild 96 n05309 (noneLeft _)) (by decide +kernel)
theorem n05310 : Solved ⟨9,0x6048412422210a1907,1,0x0⟩ :=
  fork (s:=⟨9,0x6048412422210a1907,1,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n05307 : Solved ⟨8,0x48412422210a1907,2,0x1000100000000000000000000⟩ :=
  fork (s:=⟨8,0x48412422210a1907,2,0x1000100000000000000000000⟩) (includeChild 80 n05308 (includeChild 96 n05310 (noneLeft _))) (by decide +kernel)
theorem n05312 : Solved ⟨9,0x6050412422210a1907,1,0x0⟩ :=
  fork (s:=⟨9,0x6050412422210a1907,1,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n05311 : Solved ⟨8,0x50412422210a1907,2,0x1000000000000000000000000⟩ :=
  fork (s:=⟨8,0x50412422210a1907,2,0x1000000000000000000000000⟩) (includeChild 96 n05312 (noneLeft _)) (by decide +kernel)
theorem n05313 : Solved ⟨8,0x60412422210a1907,2,0x0⟩ :=
  fork (s:=⟨8,0x60412422210a1907,2,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n05288 : Solved ⟨7,0x412422210a1907,3,0x1000101140000000000000000⟩ :=
  fork (s:=⟨7,0x412422210a1907,3,0x1000101140000000000000000⟩) (includeChild 66 n05289 (includeChild 68 n05300 (includeChild 72 n05307 (includeChild 80 n05311 (includeChild 96 n05313 (noneLeft _)))))) (by decide +kernel)
theorem n05317 : Solved ⟨10,0x504844422422210a1907,0,0x1000000000000000000000000⟩ :=
  identify 822 0xedfbca9534728610 0x4523016 (by decide +kernel)
theorem n05318 : Solved ⟨10,0x604844422422210a1907,0,0x0⟩ :=
  identify 929 0xfedbca5782394610 0x4230561 (by decide +kernel)
theorem n05316 : Solved ⟨9,0x4844422422210a1907,1,0x1000100000000000000000000⟩ :=
  fork (s:=⟨9,0x4844422422210a1907,1,0x1000100000000000000000000⟩) (includeChild 80 n05317 (includeChild 96 n05318 (noneLeft _))) (by decide +kernel)
theorem n05320 : Solved ⟨10,0x605044422422210a1907,0,0x0⟩ :=
  identify 1101 0xdcfeba2857394610 0x3420561 (by decide +kernel)
theorem n05319 : Solved ⟨9,0x5044422422210a1907,1,0x1000000000000000000000000⟩ :=
  fork (s:=⟨9,0x5044422422210a1907,1,0x1000000000000000000000000⟩) (includeChild 96 n05320 (noneLeft _)) (by decide +kernel)
theorem n05321 : Solved ⟨9,0x6044422422210a1907,1,0x0⟩ :=
  fork (s:=⟨9,0x6044422422210a1907,1,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n05315 : Solved ⟨8,0x44422422210a1907,2,0x1000101000000000000000000⟩ :=
  fork (s:=⟨8,0x44422422210a1907,2,0x1000101000000000000000000⟩) (includeChild 72 n05316 (includeChild 80 n05319 (includeChild 96 n05321 (noneLeft _)))) (by decide +kernel)
theorem n05324 : Solved ⟨10,0x605048422422210a1907,0,0x0⟩ :=
  identify 750 0xcbfeda5872396401 0x2430651 (by decide +kernel)
theorem n05323 : Solved ⟨9,0x5048422422210a1907,1,0x1000000000000000000000000⟩ :=
  fork (s:=⟨9,0x5048422422210a1907,1,0x1000000000000000000000000⟩) (includeChild 96 n05324 (noneLeft _)) (by decide +kernel)
theorem n05325 : Solved ⟨9,0x6048422422210a1907,1,0x0⟩ :=
  fork (s:=⟨9,0x6048422422210a1907,1,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n05322 : Solved ⟨8,0x48422422210a1907,2,0x1000100000000000000000000⟩ :=
  fork (s:=⟨8,0x48422422210a1907,2,0x1000100000000000000000000⟩) (includeChild 80 n05323 (includeChild 96 n05325 (noneLeft _))) (by decide +kernel)
theorem n05327 : Solved ⟨9,0x6050422422210a1907,1,0x0⟩ :=
  fork (s:=⟨9,0x6050422422210a1907,1,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n05326 : Solved ⟨8,0x50422422210a1907,2,0x1000000000000000000000000⟩ :=
  fork (s:=⟨8,0x50422422210a1907,2,0x1000000000000000000000000⟩) (includeChild 96 n05327 (noneLeft _)) (by decide +kernel)
theorem n05328 : Solved ⟨8,0x60422422210a1907,2,0x0⟩ :=
  fork (s:=⟨8,0x60422422210a1907,2,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n05314 : Solved ⟨7,0x422422210a1907,3,0x1000101100000000000000000⟩ :=
  fork (s:=⟨7,0x422422210a1907,3,0x1000101100000000000000000⟩) (includeChild 68 n05315 (includeChild 72 n05322 (includeChild 80 n05326 (includeChild 96 n05328 (noneLeft _))))) (by decide +kernel)
theorem n05332 : Solved ⟨10,0x605048442422210a1907,0,0x0⟩ :=
  identify 834 0xfecbda8562473910 0x4213056 (by decide +kernel)
theorem n05331 : Solved ⟨9,0x5048442422210a1907,1,0x1000000000000000000000000⟩ :=
  fork (s:=⟨9,0x5048442422210a1907,1,0x1000000000000000000000000⟩) (includeChild 96 n05332 (noneLeft _)) (by decide +kernel)
theorem n05333 : Solved ⟨9,0x6048442422210a1907,1,0x0⟩ :=
  fork (s:=⟨9,0x6048442422210a1907,1,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n05330 : Solved ⟨8,0x48442422210a1907,2,0x1000100000000000000000000⟩ :=
  fork (s:=⟨8,0x48442422210a1907,2,0x1000100000000000000000000⟩) (includeChild 80 n05331 (includeChild 96 n05333 (noneLeft _))) (by decide +kernel)
theorem n05335 : Solved ⟨9,0x6050442422210a1907,1,0x0⟩ :=
  fork (s:=⟨9,0x6050442422210a1907,1,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n05334 : Solved ⟨8,0x50442422210a1907,2,0x1000000000000000000000000⟩ :=
  fork (s:=⟨8,0x50442422210a1907,2,0x1000000000000000000000000⟩) (includeChild 96 n05335 (noneLeft _)) (by decide +kernel)
theorem n05336 : Solved ⟨8,0x60442422210a1907,2,0x0⟩ :=
  fork (s:=⟨8,0x60442422210a1907,2,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n05329 : Solved ⟨7,0x442422210a1907,3,0x1000101000000000000000000⟩ :=
  fork (s:=⟨7,0x442422210a1907,3,0x1000101000000000000000000⟩) (includeChild 72 n05330 (includeChild 80 n05334 (includeChild 96 n05336 (noneLeft _)))) (by decide +kernel)
theorem n05339 : Solved ⟨9,0x6050482422210a1907,1,0x0⟩ :=
  fork (s:=⟨9,0x6050482422210a1907,1,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n05338 : Solved ⟨8,0x50482422210a1907,2,0x1000000000000000000000000⟩ :=
  fork (s:=⟨8,0x50482422210a1907,2,0x1000000000000000000000000⟩) (includeChild 96 n05339 (noneLeft _)) (by decide +kernel)
theorem n05340 : Solved ⟨8,0x60482422210a1907,2,0x0⟩ :=
  fork (s:=⟨8,0x60482422210a1907,2,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n05337 : Solved ⟨7,0x482422210a1907,3,0x1000100000000000000000000⟩ :=
  fork (s:=⟨7,0x482422210a1907,3,0x1000100000000000000000000⟩) (includeChild 80 n05338 (includeChild 96 n05340 (noneLeft _))) (by decide +kernel)
theorem n05342 : Solved ⟨8,0x60502422210a1907,2,0x0⟩ :=
  fork (s:=⟨8,0x60502422210a1907,2,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n05341 : Solved ⟨7,0x502422210a1907,3,0x1000000000000000000000000⟩ :=
  fork (s:=⟨7,0x502422210a1907,3,0x1000000000000000000000000⟩) (includeChild 96 n05342 (noneLeft _)) (by decide +kernel)
theorem n05343 : Solved ⟨7,0x602422210a1907,3,0x0⟩ :=
  fork (s:=⟨7,0x602422210a1907,3,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n05202 : Solved ⟨6,0x2422210a1907,4,0x1000101160001010000000000⟩ :=
  fork (s:=⟨6,0x2422210a1907,4,0x1000101160001010000000000⟩) (includeChild 40 n05203 (includeChild 48 n05246 (includeChild 65 n05288 (includeChild 66 n05314 (includeChild 68 n05329 (includeChild 72 n05337 (includeChild 80 n05341 (includeChild 96 n05343 (noneLeft _))))))))) (by decide +kernel)
theorem n05345 : Solved ⟨7,0x302822210a1907,3,0x1000101160000000000000000⟩ :=
  smaller 0x4653201 0x6521430 5 (by decide +kernel)
theorem n05348 : Solved ⟨9,0x4442412822210a1907,1,0x1000101000000000000000000⟩ :=
  smaller 0x543876210 0x5643210 5 (by decide +kernel)
theorem n05350 : Solved ⟨10,0x504842412822210a1907,0,0x1000000000000000000000000⟩ :=
  smaller 0x5439876210 0x5643210 6 (by decide +kernel)
theorem n05351 : Solved ⟨10,0x604842412822210a1907,0,0x0⟩ :=
  identify 195 0xcbafed9543876201 0x2456310 (by decide +kernel)
theorem n05349 : Solved ⟨9,0x4842412822210a1907,1,0x1000100000000000000000000⟩ :=
  fork (s:=⟨9,0x4842412822210a1907,1,0x1000100000000000000000000⟩) (includeChild 80 n05350 (includeChild 96 n05351 (noneLeft _))) (by decide +kernel)
theorem n05353 : Solved ⟨10,0x605042412822210a1907,0,0x0⟩ :=
  identify 220 0xcbafed8529437601 0x2435610 (by decide +kernel)
theorem n05352 : Solved ⟨9,0x5042412822210a1907,1,0x1000000000000000000000000⟩ :=
  fork (s:=⟨9,0x5042412822210a1907,1,0x1000000000000000000000000⟩) (includeChild 96 n05353 (noneLeft _)) (by decide +kernel)
theorem n05354 : Solved ⟨9,0x6042412822210a1907,1,0x0⟩ :=
  fork (s:=⟨9,0x6042412822210a1907,1,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n05347 : Solved ⟨8,0x42412822210a1907,2,0x1000101100000000000000000⟩ :=
  fork (s:=⟨8,0x42412822210a1907,2,0x1000101100000000000000000⟩) (includeChild 68 n05348 (includeChild 72 n05349 (includeChild 80 n05352 (includeChild 96 n05354 (noneLeft _))))) (by decide +kernel)
theorem n05356 : Solved ⟨9,0x4844412822210a1907,1,0x1000100000000000000000000⟩ :=
  smaller 0x786453201 0x6521430 7 (by decide +kernel)
theorem n05358 : Solved ⟨10,0x605044412822210a1907,0,0x0⟩ :=
  identify 730 0xcbfeda7825493601 0x2431560 (by decide +kernel)
theorem n05357 : Solved ⟨9,0x5044412822210a1907,1,0x1000000000000000000000000⟩ :=
  fork (s:=⟨9,0x5044412822210a1907,1,0x1000000000000000000000000⟩) (includeChild 96 n05358 (noneLeft _)) (by decide +kernel)
theorem n05359 : Solved ⟨9,0x6044412822210a1907,1,0x0⟩ :=
  fork (s:=⟨9,0x6044412822210a1907,1,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n05355 : Solved ⟨8,0x44412822210a1907,2,0x1000101000000000000000000⟩ :=
  fork (s:=⟨8,0x44412822210a1907,2,0x1000101000000000000000000⟩) (includeChild 72 n05356 (includeChild 80 n05357 (includeChild 96 n05359 (noneLeft _)))) (by decide +kernel)
theorem n05360 : Solved ⟨8,0x48412822210a1907,2,0x1000100000000000000000000⟩ :=
  smaller 0x76453201 0x6521430 7 (by decide +kernel)
theorem n05361 : Solved ⟨8,0x50412822210a1907,2,0x1000000000000000000000000⟩ :=
  smaller 0x76453201 0x6521430 7 (by decide +kernel)
theorem n05362 : Solved ⟨8,0x60412822210a1907,2,0x0⟩ :=
  fork (s:=⟨8,0x60412822210a1907,2,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n05346 : Solved ⟨7,0x412822210a1907,3,0x1000101140000000000000000⟩ :=
  fork (s:=⟨7,0x412822210a1907,3,0x1000101140000000000000000⟩) (includeChild 66 n05347 (includeChild 68 n05355 (includeChild 72 n05360 (includeChild 80 n05361 (includeChild 96 n05362 (noneLeft _)))))) (by decide +kernel)
theorem n05366 : Solved ⟨10,0x504844422822210a1907,0,0x1000000000000000000000000⟩ :=
  identify 720 0xedcbfa9734562810 0x4250163 (by decide +kernel)
theorem n05367 : Solved ⟨10,0x604844422822210a1907,0,0x0⟩ :=
  identify 895 0xfedcba7394568210 0x4205613 (by decide +kernel)
theorem n05365 : Solved ⟨9,0x4844422822210a1907,1,0x1000100000000000000000000⟩ :=
  fork (s:=⟨9,0x4844422822210a1907,1,0x1000100000000000000000000⟩) (includeChild 80 n05366 (includeChild 96 n05367 (noneLeft _))) (by decide +kernel)
theorem n05369 : Solved ⟨10,0x605044422822210a1907,0,0x0⟩ :=
  identify 748 0xcbfeda7852394601 0x2430561 (by decide +kernel)
theorem n05368 : Solved ⟨9,0x5044422822210a1907,1,0x1000000000000000000000000⟩ :=
  fork (s:=⟨9,0x5044422822210a1907,1,0x1000000000000000000000000⟩) (includeChild 96 n05369 (noneLeft _)) (by decide +kernel)
theorem n05370 : Solved ⟨9,0x6044422822210a1907,1,0x0⟩ :=
  fork (s:=⟨9,0x6044422822210a1907,1,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n05364 : Solved ⟨8,0x44422822210a1907,2,0x1000101000000000000000000⟩ :=
  fork (s:=⟨8,0x44422822210a1907,2,0x1000101000000000000000000⟩) (includeChild 72 n05365 (includeChild 80 n05368 (includeChild 96 n05370 (noneLeft _)))) (by decide +kernel)
theorem n05372 : Solved ⟨9,0x5048422822210a1907,1,0x1000000000000000000000000⟩ :=
  smaller 0x687453201 0x6521430 7 (by decide +kernel)
theorem n05373 : Solved ⟨9,0x6048422822210a1907,1,0x0⟩ :=
  fork (s:=⟨9,0x6048422822210a1907,1,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n05371 : Solved ⟨8,0x48422822210a1907,2,0x1000100000000000000000000⟩ :=
  fork (s:=⟨8,0x48422822210a1907,2,0x1000100000000000000000000⟩) (includeChild 80 n05372 (includeChild 96 n05373 (noneLeft _))) (by decide +kernel)
theorem n05375 : Solved ⟨9,0x6050422822210a1907,1,0x0⟩ :=
  fork (s:=⟨9,0x6050422822210a1907,1,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n05374 : Solved ⟨8,0x50422822210a1907,2,0x1000000000000000000000000⟩ :=
  fork (s:=⟨8,0x50422822210a1907,2,0x1000000000000000000000000⟩) (includeChild 96 n05375 (noneLeft _)) (by decide +kernel)
theorem n05376 : Solved ⟨8,0x60422822210a1907,2,0x0⟩ :=
  fork (s:=⟨8,0x60422822210a1907,2,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n05363 : Solved ⟨7,0x422822210a1907,3,0x1000101100000000000000000⟩ :=
  fork (s:=⟨7,0x422822210a1907,3,0x1000101100000000000000000⟩) (includeChild 68 n05364 (includeChild 72 n05371 (includeChild 80 n05374 (includeChild 96 n05376 (noneLeft _))))) (by decide +kernel)
theorem n05378 : Solved ⟨8,0x48442822210a1907,2,0x1000100000000000000000000⟩ :=
  smaller 0x67453201 0x6521430 6 (by decide +kernel)
theorem n05380 : Solved ⟨9,0x6050442822210a1907,1,0x0⟩ :=
  fork (s:=⟨9,0x6050442822210a1907,1,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n05379 : Solved ⟨8,0x50442822210a1907,2,0x1000000000000000000000000⟩ :=
  fork (s:=⟨8,0x50442822210a1907,2,0x1000000000000000000000000⟩) (includeChild 96 n05380 (noneLeft _)) (by decide +kernel)
theorem n05381 : Solved ⟨8,0x60442822210a1907,2,0x0⟩ :=
  fork (s:=⟨8,0x60442822210a1907,2,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n05377 : Solved ⟨7,0x442822210a1907,3,0x1000101000000000000000000⟩ :=
  fork (s:=⟨7,0x442822210a1907,3,0x1000101000000000000000000⟩) (includeChild 72 n05378 (includeChild 80 n05379 (includeChild 96 n05381 (noneLeft _)))) (by decide +kernel)
theorem n05382 : Solved ⟨7,0x482822210a1907,3,0x1000100000000000000000000⟩ :=
  smaller 0x6453201 0x6521430 6 (by decide +kernel)
theorem n05383 : Solved ⟨7,0x502822210a1907,3,0x1000000000000000000000000⟩ :=
  smaller 0x6453201 0x6521430 6 (by decide +kernel)
theorem n05384 : Solved ⟨7,0x602822210a1907,3,0x0⟩ :=
  fork (s:=⟨7,0x602822210a1907,3,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n05344 : Solved ⟨6,0x2822210a1907,4,0x1000101160001000000000000⟩ :=
  fork (s:=⟨6,0x2822210a1907,4,0x1000101160001000000000000⟩) (includeChild 48 n05345 (includeChild 65 n05346 (includeChild 66 n05363 (includeChild 68 n05377 (includeChild 72 n05382 (includeChild 80 n05383 (includeChild 96 n05384 (noneLeft _)))))))) (by decide +kernel)
theorem n05388 : Solved ⟨9,0x4442413022210a1907,1,0x1000101000000000000000000⟩ :=
  smaller 0x543876210 0x5643210 5 (by decide +kernel)
theorem n05389 : Solved ⟨9,0x4842413022210a1907,1,0x1000100000000000000000000⟩ :=
  smaller 0x543876210 0x5643210 5 (by decide +kernel)
theorem n05391 : Solved ⟨10,0x605042413022210a1907,0,0x0⟩ :=
  identify 219 0xcbaedf2589437601 0x2345610 (by decide +kernel)
theorem n05390 : Solved ⟨9,0x5042413022210a1907,1,0x1000000000000000000000000⟩ :=
  fork (s:=⟨9,0x5042413022210a1907,1,0x1000000000000000000000000⟩) (includeChild 96 n05391 (noneLeft _)) (by decide +kernel)
theorem n05392 : Solved ⟨9,0x6042413022210a1907,1,0x0⟩ :=
  fork (s:=⟨9,0x6042413022210a1907,1,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n05387 : Solved ⟨8,0x42413022210a1907,2,0x1000101100000000000000000⟩ :=
  fork (s:=⟨8,0x42413022210a1907,2,0x1000101100000000000000000⟩) (includeChild 68 n05388 (includeChild 72 n05389 (includeChild 80 n05390 (includeChild 96 n05392 (noneLeft _))))) (by decide +kernel)
theorem n05395 : Solved ⟨10,0x504844413022210a1907,0,0x1000000000000000000000000⟩ :=
  smaller 0x4537986201 0x5621430 5 (by decide +kernel)
theorem n05396 : Solved ⟨10,0x604844413022210a1907,0,0x0⟩ :=
  identify 733 0xcbfeda7528493601 0x2431560 (by decide +kernel)
theorem n05394 : Solved ⟨9,0x4844413022210a1907,1,0x1000100000000000000000000⟩ :=
  fork (s:=⟨9,0x4844413022210a1907,1,0x1000100000000000000000000⟩) (includeChild 80 n05395 (includeChild 96 n05396 (noneLeft _))) (by decide +kernel)
theorem n05398 : Solved ⟨10,0x605044413022210a1907,0,0x0⟩ :=
  identify 737 0xcbedfa7258493601 0x2341560 (by decide +kernel)
theorem n05397 : Solved ⟨9,0x5044413022210a1907,1,0x1000000000000000000000000⟩ :=
  fork (s:=⟨9,0x5044413022210a1907,1,0x1000000000000000000000000⟩) (includeChild 96 n05398 (noneLeft _)) (by decide +kernel)
theorem n05399 : Solved ⟨9,0x6044413022210a1907,1,0x0⟩ :=
  fork (s:=⟨9,0x6044413022210a1907,1,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n05393 : Solved ⟨8,0x44413022210a1907,2,0x1000101000000000000000000⟩ :=
  fork (s:=⟨8,0x44413022210a1907,2,0x1000101000000000000000000⟩) (includeChild 72 n05394 (includeChild 80 n05397 (includeChild 96 n05399 (noneLeft _)))) (by decide +kernel)
theorem n05401 : Solved ⟨9,0x5048413022210a1907,1,0x1000000000000000000000000⟩ :=
  smaller 0x453876201 0x5621430 5 (by decide +kernel)
theorem n05402 : Solved ⟨9,0x6048413022210a1907,1,0x0⟩ :=
  fork (s:=⟨9,0x6048413022210a1907,1,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n05400 : Solved ⟨8,0x48413022210a1907,2,0x1000100000000000000000000⟩ :=
  fork (s:=⟨8,0x48413022210a1907,2,0x1000100000000000000000000⟩) (includeChild 80 n05401 (includeChild 96 n05402 (noneLeft _))) (by decide +kernel)
theorem n05404 : Solved ⟨9,0x6050413022210a1907,1,0x0⟩ :=
  fork (s:=⟨9,0x6050413022210a1907,1,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n05403 : Solved ⟨8,0x50413022210a1907,2,0x1000000000000000000000000⟩ :=
  fork (s:=⟨8,0x50413022210a1907,2,0x1000000000000000000000000⟩) (includeChild 96 n05404 (noneLeft _)) (by decide +kernel)
theorem n05405 : Solved ⟨8,0x60413022210a1907,2,0x0⟩ :=
  fork (s:=⟨8,0x60413022210a1907,2,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n05386 : Solved ⟨7,0x413022210a1907,3,0x1000101140000000000000000⟩ :=
  fork (s:=⟨7,0x413022210a1907,3,0x1000101140000000000000000⟩) (includeChild 66 n05387 (includeChild 68 n05393 (includeChild 72 n05400 (includeChild 80 n05403 (includeChild 96 n05405 (noneLeft _)))))) (by decide +kernel)
theorem n05409 : Solved ⟨10,0x504844423022210a1907,0,0x1000000000000000000000000⟩ :=
  identify 444 0xcbfdea7534829601 0x2534061 (by decide +kernel)
theorem n05410 : Solved ⟨10,0x604844423022210a1907,0,0x0⟩ :=
  identify 749 0xcbfeda7582394601 0x2430561 (by decide +kernel)
theorem n05408 : Solved ⟨9,0x4844423022210a1907,1,0x1000100000000000000000000⟩ :=
  fork (s:=⟨9,0x4844423022210a1907,1,0x1000100000000000000000000⟩) (includeChild 80 n05409 (includeChild 96 n05410 (noneLeft _))) (by decide +kernel)
theorem n05412 : Solved ⟨10,0x605044423022210a1907,0,0x0⟩ :=
  identify 747 0xcbedfa7258394601 0x2340561 (by decide +kernel)
theorem n05411 : Solved ⟨9,0x5044423022210a1907,1,0x1000000000000000000000000⟩ :=
  fork (s:=⟨9,0x5044423022210a1907,1,0x1000000000000000000000000⟩) (includeChild 96 n05412 (noneLeft _)) (by decide +kernel)
theorem n05413 : Solved ⟨9,0x6044423022210a1907,1,0x0⟩ :=
  fork (s:=⟨9,0x6044423022210a1907,1,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n05407 : Solved ⟨8,0x44423022210a1907,2,0x1000101000000000000000000⟩ :=
  fork (s:=⟨8,0x44423022210a1907,2,0x1000101000000000000000000⟩) (includeChild 72 n05408 (includeChild 80 n05411 (includeChild 96 n05413 (noneLeft _)))) (by decide +kernel)
theorem n05416 : Solved ⟨10,0x605048423022210a1907,0,0x0⟩ :=
  identify 709 0xdcbefa7258394601 0x2340561 (by decide +kernel)
theorem n05415 : Solved ⟨9,0x5048423022210a1907,1,0x1000000000000000000000000⟩ :=
  fork (s:=⟨9,0x5048423022210a1907,1,0x1000000000000000000000000⟩) (includeChild 96 n05416 (noneLeft _)) (by decide +kernel)
theorem n05417 : Solved ⟨9,0x6048423022210a1907,1,0x0⟩ :=
  fork (s:=⟨9,0x6048423022210a1907,1,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n05414 : Solved ⟨8,0x48423022210a1907,2,0x1000100000000000000000000⟩ :=
  fork (s:=⟨8,0x48423022210a1907,2,0x1000100000000000000000000⟩) (includeChild 80 n05415 (includeChild 96 n05417 (noneLeft _))) (by decide +kernel)
theorem n05419 : Solved ⟨9,0x6050423022210a1907,1,0x0⟩ :=
  fork (s:=⟨9,0x6050423022210a1907,1,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n05418 : Solved ⟨8,0x50423022210a1907,2,0x1000000000000000000000000⟩ :=
  fork (s:=⟨8,0x50423022210a1907,2,0x1000000000000000000000000⟩) (includeChild 96 n05419 (noneLeft _)) (by decide +kernel)
theorem n05420 : Solved ⟨8,0x60423022210a1907,2,0x0⟩ :=
  fork (s:=⟨8,0x60423022210a1907,2,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n05406 : Solved ⟨7,0x423022210a1907,3,0x1000101100000000000000000⟩ :=
  fork (s:=⟨7,0x423022210a1907,3,0x1000101100000000000000000⟩) (includeChild 68 n05407 (includeChild 72 n05414 (includeChild 80 n05418 (includeChild 96 n05420 (noneLeft _))))) (by decide +kernel)
theorem n05424 : Solved ⟨10,0x605048443022210a1907,0,0x0⟩ :=
  identify 833 0xdcfeba6582743901 0x2431056 (by decide +kernel)
theorem n05423 : Solved ⟨9,0x5048443022210a1907,1,0x1000000000000000000000000⟩ :=
  fork (s:=⟨9,0x5048443022210a1907,1,0x1000000000000000000000000⟩) (includeChild 96 n05424 (noneLeft _)) (by decide +kernel)
theorem n05425 : Solved ⟨9,0x6048443022210a1907,1,0x0⟩ :=
  fork (s:=⟨9,0x6048443022210a1907,1,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n05422 : Solved ⟨8,0x48443022210a1907,2,0x1000100000000000000000000⟩ :=
  fork (s:=⟨8,0x48443022210a1907,2,0x1000100000000000000000000⟩) (includeChild 80 n05423 (includeChild 96 n05425 (noneLeft _))) (by decide +kernel)
theorem n05427 : Solved ⟨9,0x6050443022210a1907,1,0x0⟩ :=
  fork (s:=⟨9,0x6050443022210a1907,1,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n05426 : Solved ⟨8,0x50443022210a1907,2,0x1000000000000000000000000⟩ :=
  fork (s:=⟨8,0x50443022210a1907,2,0x1000000000000000000000000⟩) (includeChild 96 n05427 (noneLeft _)) (by decide +kernel)
theorem n05428 : Solved ⟨8,0x60443022210a1907,2,0x0⟩ :=
  fork (s:=⟨8,0x60443022210a1907,2,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n05421 : Solved ⟨7,0x443022210a1907,3,0x1000101000000000000000000⟩ :=
  fork (s:=⟨7,0x443022210a1907,3,0x1000101000000000000000000⟩) (includeChild 72 n05422 (includeChild 80 n05426 (includeChild 96 n05428 (noneLeft _)))) (by decide +kernel)
theorem n05431 : Solved ⟨9,0x6050483022210a1907,1,0x0⟩ :=
  fork (s:=⟨9,0x6050483022210a1907,1,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n05430 : Solved ⟨8,0x50483022210a1907,2,0x1000000000000000000000000⟩ :=
  fork (s:=⟨8,0x50483022210a1907,2,0x1000000000000000000000000⟩) (includeChild 96 n05431 (noneLeft _)) (by decide +kernel)
theorem n05432 : Solved ⟨8,0x60483022210a1907,2,0x0⟩ :=
  fork (s:=⟨8,0x60483022210a1907,2,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n05429 : Solved ⟨7,0x483022210a1907,3,0x1000100000000000000000000⟩ :=
  fork (s:=⟨7,0x483022210a1907,3,0x1000100000000000000000000⟩) (includeChild 80 n05430 (includeChild 96 n05432 (noneLeft _))) (by decide +kernel)
theorem n05434 : Solved ⟨8,0x60503022210a1907,2,0x0⟩ :=
  fork (s:=⟨8,0x60503022210a1907,2,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n05433 : Solved ⟨7,0x503022210a1907,3,0x1000000000000000000000000⟩ :=
  fork (s:=⟨7,0x503022210a1907,3,0x1000000000000000000000000⟩) (includeChild 96 n05434 (noneLeft _)) (by decide +kernel)
theorem n05435 : Solved ⟨7,0x603022210a1907,3,0x0⟩ :=
  fork (s:=⟨7,0x603022210a1907,3,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n05385 : Solved ⟨6,0x3022210a1907,4,0x1000101160000000000000000⟩ :=
  fork (s:=⟨6,0x3022210a1907,4,0x1000101160000000000000000⟩) (includeChild 65 n05386 (includeChild 66 n05406 (includeChild 68 n05421 (includeChild 72 n05429 (includeChild 80 n05433 (includeChild 96 n05435 (noneLeft _))))))) (by decide +kernel)
theorem n05438 : Solved ⟨8,0x44424122210a1907,2,0x1000101000000000000000000⟩ :=
  smaller 0x43765210 0x5643210 5 (by decide +kernel)
theorem n05439 : Solved ⟨8,0x48424122210a1907,2,0x1000100000000000000000000⟩ :=
  smaller 0x43765210 0x5643210 5 (by decide +kernel)
theorem n05440 : Solved ⟨8,0x50424122210a1907,2,0x1000000000000000000000000⟩ :=
  smaller 0x43765210 0x5643210 5 (by decide +kernel)
theorem n05441 : Solved ⟨8,0x60424122210a1907,2,0x0⟩ :=
  fork (s:=⟨8,0x60424122210a1907,2,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n05437 : Solved ⟨7,0x424122210a1907,3,0x1000101100000000000000000⟩ :=
  fork (s:=⟨7,0x424122210a1907,3,0x1000101100000000000000000⟩) (includeChild 68 n05438 (includeChild 72 n05439 (includeChild 80 n05440 (includeChild 96 n05441 (noneLeft _))))) (by decide +kernel)
theorem n05443 : Solved ⟨8,0x48444122210a1907,2,0x1000100000000000000000000⟩ :=
  smaller 0x43675201 0x5621430 5 (by decide +kernel)
theorem n05445 : Solved ⟨9,0x6050444122210a1907,1,0x0⟩ :=
  fork (s:=⟨9,0x6050444122210a1907,1,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n05444 : Solved ⟨8,0x50444122210a1907,2,0x1000000000000000000000000⟩ :=
  fork (s:=⟨8,0x50444122210a1907,2,0x1000000000000000000000000⟩) (includeChild 96 n05445 (noneLeft _)) (by decide +kernel)
theorem n05446 : Solved ⟨8,0x60444122210a1907,2,0x0⟩ :=
  fork (s:=⟨8,0x60444122210a1907,2,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n05442 : Solved ⟨7,0x444122210a1907,3,0x1000101000000000000000000⟩ :=
  fork (s:=⟨7,0x444122210a1907,3,0x1000101000000000000000000⟩) (includeChild 72 n05443 (includeChild 80 n05444 (includeChild 96 n05446 (noneLeft _)))) (by decide +kernel)
theorem n05448 : Solved ⟨8,0x50484122210a1907,2,0x1000000000000000000000000⟩ :=
  smaller 0x43765201 0x5621430 5 (by decide +kernel)
theorem n05449 : Solved ⟨8,0x60484122210a1907,2,0x0⟩ :=
  fork (s:=⟨8,0x60484122210a1907,2,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n05447 : Solved ⟨7,0x484122210a1907,3,0x1000100000000000000000000⟩ :=
  fork (s:=⟨7,0x484122210a1907,3,0x1000100000000000000000000⟩) (includeChild 80 n05448 (includeChild 96 n05449 (noneLeft _))) (by decide +kernel)
theorem n05451 : Solved ⟨8,0x60504122210a1907,2,0x0⟩ :=
  fork (s:=⟨8,0x60504122210a1907,2,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n05450 : Solved ⟨7,0x504122210a1907,3,0x1000000000000000000000000⟩ :=
  fork (s:=⟨7,0x504122210a1907,3,0x1000000000000000000000000⟩) (includeChild 96 n05451 (noneLeft _)) (by decide +kernel)
theorem n05452 : Solved ⟨7,0x604122210a1907,3,0x0⟩ :=
  fork (s:=⟨7,0x604122210a1907,3,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n05436 : Solved ⟨6,0x4122210a1907,4,0x1000101140000000000000000⟩ :=
  fork (s:=⟨6,0x4122210a1907,4,0x1000101140000000000000000⟩) (includeChild 66 n05437 (includeChild 68 n05442 (includeChild 72 n05447 (includeChild 80 n05450 (includeChild 96 n05452 (noneLeft _)))))) (by decide +kernel)
theorem n05457 : Solved ⟨10,0x605048444222210a1907,0,0x0⟩ :=
  overfull 6 (by decide +kernel)
theorem n05456 : Solved ⟨9,0x5048444222210a1907,1,0x1000000000000000000000000⟩ :=
  fork (s:=⟨9,0x5048444222210a1907,1,0x1000000000000000000000000⟩) (includeChild 96 n05457 (noneLeft _)) (by decide +kernel)
theorem n05458 : Solved ⟨9,0x6048444222210a1907,1,0x0⟩ :=
  fork (s:=⟨9,0x6048444222210a1907,1,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n05455 : Solved ⟨8,0x48444222210a1907,2,0x1000100000000000000000000⟩ :=
  fork (s:=⟨8,0x48444222210a1907,2,0x1000100000000000000000000⟩) (includeChild 80 n05456 (includeChild 96 n05458 (noneLeft _))) (by decide +kernel)
theorem n05460 : Solved ⟨9,0x6050444222210a1907,1,0x0⟩ :=
  fork (s:=⟨9,0x6050444222210a1907,1,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n05459 : Solved ⟨8,0x50444222210a1907,2,0x1000000000000000000000000⟩ :=
  fork (s:=⟨8,0x50444222210a1907,2,0x1000000000000000000000000⟩) (includeChild 96 n05460 (noneLeft _)) (by decide +kernel)
theorem n05461 : Solved ⟨8,0x60444222210a1907,2,0x0⟩ :=
  fork (s:=⟨8,0x60444222210a1907,2,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n05454 : Solved ⟨7,0x444222210a1907,3,0x1000101000000000000000000⟩ :=
  fork (s:=⟨7,0x444222210a1907,3,0x1000101000000000000000000⟩) (includeChild 72 n05455 (includeChild 80 n05459 (includeChild 96 n05461 (noneLeft _)))) (by decide +kernel)
theorem n05464 : Solved ⟨9,0x6050484222210a1907,1,0x0⟩ :=
  fork (s:=⟨9,0x6050484222210a1907,1,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n05463 : Solved ⟨8,0x50484222210a1907,2,0x1000000000000000000000000⟩ :=
  fork (s:=⟨8,0x50484222210a1907,2,0x1000000000000000000000000⟩) (includeChild 96 n05464 (noneLeft _)) (by decide +kernel)
theorem n05465 : Solved ⟨8,0x60484222210a1907,2,0x0⟩ :=
  fork (s:=⟨8,0x60484222210a1907,2,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n05462 : Solved ⟨7,0x484222210a1907,3,0x1000100000000000000000000⟩ :=
  fork (s:=⟨7,0x484222210a1907,3,0x1000100000000000000000000⟩) (includeChild 80 n05463 (includeChild 96 n05465 (noneLeft _))) (by decide +kernel)
theorem n05467 : Solved ⟨8,0x60504222210a1907,2,0x0⟩ :=
  fork (s:=⟨8,0x60504222210a1907,2,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n05466 : Solved ⟨7,0x504222210a1907,3,0x1000000000000000000000000⟩ :=
  fork (s:=⟨7,0x504222210a1907,3,0x1000000000000000000000000⟩) (includeChild 96 n05467 (noneLeft _)) (by decide +kernel)
theorem n05468 : Solved ⟨7,0x604222210a1907,3,0x0⟩ :=
  fork (s:=⟨7,0x604222210a1907,3,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n05453 : Solved ⟨6,0x4222210a1907,4,0x1000101100000000000000000⟩ :=
  fork (s:=⟨6,0x4222210a1907,4,0x1000101100000000000000000⟩) (includeChild 68 n05454 (includeChild 72 n05462 (includeChild 80 n05466 (includeChild 96 n05468 (noneLeft _))))) (by decide +kernel)
theorem n05472 : Solved ⟨9,0x6050484422210a1907,1,0x0⟩ :=
  fork (s:=⟨9,0x6050484422210a1907,1,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n05471 : Solved ⟨8,0x50484422210a1907,2,0x1000000000000000000000000⟩ :=
  fork (s:=⟨8,0x50484422210a1907,2,0x1000000000000000000000000⟩) (includeChild 96 n05472 (noneLeft _)) (by decide +kernel)
theorem n05473 : Solved ⟨8,0x60484422210a1907,2,0x0⟩ :=
  fork (s:=⟨8,0x60484422210a1907,2,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n05470 : Solved ⟨7,0x484422210a1907,3,0x1000100000000000000000000⟩ :=
  fork (s:=⟨7,0x484422210a1907,3,0x1000100000000000000000000⟩) (includeChild 80 n05471 (includeChild 96 n05473 (noneLeft _))) (by decide +kernel)
theorem n05475 : Solved ⟨8,0x60504422210a1907,2,0x0⟩ :=
  fork (s:=⟨8,0x60504422210a1907,2,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n05474 : Solved ⟨7,0x504422210a1907,3,0x1000000000000000000000000⟩ :=
  fork (s:=⟨7,0x504422210a1907,3,0x1000000000000000000000000⟩) (includeChild 96 n05475 (noneLeft _)) (by decide +kernel)
theorem n05476 : Solved ⟨7,0x604422210a1907,3,0x0⟩ :=
  fork (s:=⟨7,0x604422210a1907,3,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n05469 : Solved ⟨6,0x4422210a1907,4,0x1000101000000000000000000⟩ :=
  fork (s:=⟨6,0x4422210a1907,4,0x1000101000000000000000000⟩) (includeChild 72 n05470 (includeChild 80 n05474 (includeChild 96 n05476 (noneLeft _)))) (by decide +kernel)
theorem n05479 : Solved ⟨8,0x60504822210a1907,2,0x0⟩ :=
  fork (s:=⟨8,0x60504822210a1907,2,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n05478 : Solved ⟨7,0x504822210a1907,3,0x1000000000000000000000000⟩ :=
  fork (s:=⟨7,0x504822210a1907,3,0x1000000000000000000000000⟩) (includeChild 96 n05479 (noneLeft _)) (by decide +kernel)
theorem n05480 : Solved ⟨7,0x604822210a1907,3,0x0⟩ :=
  fork (s:=⟨7,0x604822210a1907,3,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n05477 : Solved ⟨6,0x4822210a1907,4,0x1000100000000000000000000⟩ :=
  fork (s:=⟨6,0x4822210a1907,4,0x1000100000000000000000000⟩) (includeChild 80 n05478 (includeChild 96 n05480 (noneLeft _))) (by decide +kernel)
theorem n05482 : Solved ⟨7,0x605022210a1907,3,0x0⟩ :=
  fork (s:=⟨7,0x605022210a1907,3,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n05481 : Solved ⟨6,0x5022210a1907,4,0x1000000000000000000000000⟩ :=
  fork (s:=⟨6,0x5022210a1907,4,0x1000000000000000000000000⟩) (includeChild 96 n05482 (noneLeft _)) (by decide +kernel)
theorem n05483 : Solved ⟨6,0x6022210a1907,4,0x0⟩ :=
  fork (s:=⟨6,0x6022210a1907,4,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n05201 : Solved ⟨5,0x22210a1907,5,0x1000101160001011000000000⟩ :=
  fork (s:=⟨5,0x22210a1907,5,0x1000101160001011000000000⟩) (includeChild 36 n05202 (includeChild 40 n05344 (includeChild 48 n05385 (includeChild 65 n05436 (includeChild 66 n05453 (includeChild 68 n05469 (includeChild 72 n05477 (includeChild 80 n05481 (includeChild 96 n05483 (noneLeft _)))))))))) (by decide +kernel)
theorem n05485 : Solved ⟨6,0x2824210a1907,4,0x1000101160001000000000000⟩ :=
  smaller 0x453201 0x6521430 4 (by decide +kernel)
theorem n05488 : Solved ⟨8,0x42413024210a1907,2,0x1000101100000000000000000⟩ :=
  smaller 0x54376210 0x5643210 4 (by decide +kernel)
theorem n05490 : Solved ⟨9,0x4844413024210a1907,1,0x1000100000000000000000000⟩ :=
  smaller 0x543876210 0x5643210 5 (by decide +kernel)
theorem n05492 : Solved ⟨10,0x605044413024210a1907,0,0x0⟩ :=
  identify 966 0xedbacf2748596310 0x3124650 (by decide +kernel)
theorem n05491 : Solved ⟨9,0x5044413024210a1907,1,0x1000000000000000000000000⟩ :=
  fork (s:=⟨9,0x5044413024210a1907,1,0x1000000000000000000000000⟩) (includeChild 96 n05492 (noneLeft _)) (by decide +kernel)
theorem n05493 : Solved ⟨9,0x6044413024210a1907,1,0x0⟩ :=
  fork (s:=⟨9,0x6044413024210a1907,1,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n05489 : Solved ⟨8,0x44413024210a1907,2,0x1000101000000000000000000⟩ :=
  fork (s:=⟨8,0x44413024210a1907,2,0x1000101000000000000000000⟩) (includeChild 72 n05490 (includeChild 80 n05491 (includeChild 96 n05493 (noneLeft _)))) (by decide +kernel)
theorem n05494 : Solved ⟨8,0x48413024210a1907,2,0x1000100000000000000000000⟩ :=
  smaller 0x76453201 0x6521430 7 (by decide +kernel)
theorem n05495 : Solved ⟨8,0x50413024210a1907,2,0x1000000000000000000000000⟩ :=
  smaller 0x76453201 0x6521430 7 (by decide +kernel)
theorem n05496 : Solved ⟨8,0x60413024210a1907,2,0x0⟩ :=
  fork (s:=⟨8,0x60413024210a1907,2,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n05487 : Solved ⟨7,0x413024210a1907,3,0x1000101140000000000000000⟩ :=
  fork (s:=⟨7,0x413024210a1907,3,0x1000101140000000000000000⟩) (includeChild 66 n05488 (includeChild 68 n05489 (includeChild 72 n05494 (includeChild 80 n05495 (includeChild 96 n05496 (noneLeft _)))))) (by decide +kernel)
theorem n05500 : Solved ⟨10,0x504844423024210a1907,0,0x1000000000000000000000000⟩ :=
  identify 609 0xfdbcea4532867910 0x5312406 (by decide +kernel)
theorem n05501 : Solved ⟨10,0x604844423024210a1907,0,0x0⟩ :=
  identify 835 0xfecbda5742683910 0x4213065 (by decide +kernel)
theorem n05499 : Solved ⟨9,0x4844423024210a1907,1,0x1000100000000000000000000⟩ :=
  fork (s:=⟨9,0x4844423024210a1907,1,0x1000100000000000000000000⟩) (includeChild 80 n05500 (includeChild 96 n05501 (noneLeft _))) (by decide +kernel)
theorem n05503 : Solved ⟨10,0x605044423024210a1907,0,0x0⟩ :=
  identify 881 0xedcbfa2476583910 0x3214056 (by decide +kernel)
theorem n05502 : Solved ⟨9,0x5044423024210a1907,1,0x1000000000000000000000000⟩ :=
  fork (s:=⟨9,0x5044423024210a1907,1,0x1000000000000000000000000⟩) (includeChild 96 n05503 (noneLeft _)) (by decide +kernel)
theorem n05504 : Solved ⟨9,0x6044423024210a1907,1,0x0⟩ :=
  fork (s:=⟨9,0x6044423024210a1907,1,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n05498 : Solved ⟨8,0x44423024210a1907,2,0x1000101000000000000000000⟩ :=
  fork (s:=⟨8,0x44423024210a1907,2,0x1000101000000000000000000⟩) (includeChild 72 n05499 (includeChild 80 n05502 (includeChild 96 n05504 (noneLeft _)))) (by decide +kernel)
theorem n05506 : Solved ⟨9,0x5048423024210a1907,1,0x1000000000000000000000000⟩ :=
  smaller 0x687453201 0x6521430 7 (by decide +kernel)
theorem n05507 : Solved ⟨9,0x6048423024210a1907,1,0x0⟩ :=
  fork (s:=⟨9,0x6048423024210a1907,1,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n05505 : Solved ⟨8,0x48423024210a1907,2,0x1000100000000000000000000⟩ :=
  fork (s:=⟨8,0x48423024210a1907,2,0x1000100000000000000000000⟩) (includeChild 80 n05506 (includeChild 96 n05507 (noneLeft _))) (by decide +kernel)
theorem n05509 : Solved ⟨9,0x6050423024210a1907,1,0x0⟩ :=
  fork (s:=⟨9,0x6050423024210a1907,1,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n05508 : Solved ⟨8,0x50423024210a1907,2,0x1000000000000000000000000⟩ :=
  fork (s:=⟨8,0x50423024210a1907,2,0x1000000000000000000000000⟩) (includeChild 96 n05509 (noneLeft _)) (by decide +kernel)
theorem n05510 : Solved ⟨8,0x60423024210a1907,2,0x0⟩ :=
  fork (s:=⟨8,0x60423024210a1907,2,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n05497 : Solved ⟨7,0x423024210a1907,3,0x1000101100000000000000000⟩ :=
  fork (s:=⟨7,0x423024210a1907,3,0x1000101100000000000000000⟩) (includeChild 68 n05498 (includeChild 72 n05505 (includeChild 80 n05508 (includeChild 96 n05510 (noneLeft _))))) (by decide +kernel)
theorem n05512 : Solved ⟨8,0x48443024210a1907,2,0x1000100000000000000000000⟩ :=
  smaller 0x67453201 0x6521430 6 (by decide +kernel)
theorem n05514 : Solved ⟨9,0x6050443024210a1907,1,0x0⟩ :=
  fork (s:=⟨9,0x6050443024210a1907,1,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n05513 : Solved ⟨8,0x50443024210a1907,2,0x1000000000000000000000000⟩ :=
  fork (s:=⟨8,0x50443024210a1907,2,0x1000000000000000000000000⟩) (includeChild 96 n05514 (noneLeft _)) (by decide +kernel)
theorem n05515 : Solved ⟨8,0x60443024210a1907,2,0x0⟩ :=
  fork (s:=⟨8,0x60443024210a1907,2,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n05511 : Solved ⟨7,0x443024210a1907,3,0x1000101000000000000000000⟩ :=
  fork (s:=⟨7,0x443024210a1907,3,0x1000101000000000000000000⟩) (includeChild 72 n05512 (includeChild 80 n05513 (includeChild 96 n05515 (noneLeft _)))) (by decide +kernel)
theorem n05516 : Solved ⟨7,0x483024210a1907,3,0x1000100000000000000000000⟩ :=
  smaller 0x6453201 0x6521430 6 (by decide +kernel)
theorem n05517 : Solved ⟨7,0x503024210a1907,3,0x1000000000000000000000000⟩ :=
  smaller 0x6453201 0x6521430 6 (by decide +kernel)
theorem n05518 : Solved ⟨7,0x603024210a1907,3,0x0⟩ :=
  fork (s:=⟨7,0x603024210a1907,3,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n05486 : Solved ⟨6,0x3024210a1907,4,0x1000101160000000000000000⟩ :=
  fork (s:=⟨6,0x3024210a1907,4,0x1000101160000000000000000⟩) (includeChild 65 n05487 (includeChild 66 n05497 (includeChild 68 n05511 (includeChild 72 n05516 (includeChild 80 n05517 (includeChild 96 n05518 (noneLeft _))))))) (by decide +kernel)
theorem n05520 : Solved ⟨7,0x424124210a1907,3,0x1000101100000000000000000⟩ :=
  smaller 0x4365210 0x5643210 4 (by decide +kernel)
theorem n05522 : Solved ⟨8,0x48444124210a1907,2,0x1000100000000000000000000⟩ :=
  smaller 0x43765210 0x5643210 5 (by decide +kernel)
theorem n05523 : Solved ⟨8,0x50444124210a1907,2,0x1000000000000000000000000⟩ :=
  smaller 0x43765210 0x5643210 5 (by decide +kernel)
theorem n05524 : Solved ⟨8,0x60444124210a1907,2,0x0⟩ :=
  fork (s:=⟨8,0x60444124210a1907,2,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n05521 : Solved ⟨7,0x444124210a1907,3,0x1000101000000000000000000⟩ :=
  fork (s:=⟨7,0x444124210a1907,3,0x1000101000000000000000000⟩) (includeChild 72 n05522 (includeChild 80 n05523 (includeChild 96 n05524 (noneLeft _)))) (by decide +kernel)
theorem n05525 : Solved ⟨7,0x484124210a1907,3,0x1000100000000000000000000⟩ :=
  smaller 0x4365201 0x5621430 4 (by decide +kernel)
theorem n05527 : Solved ⟨8,0x60504124210a1907,2,0x0⟩ :=
  fork (s:=⟨8,0x60504124210a1907,2,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n05526 : Solved ⟨7,0x504124210a1907,3,0x1000000000000000000000000⟩ :=
  fork (s:=⟨7,0x504124210a1907,3,0x1000000000000000000000000⟩) (includeChild 96 n05527 (noneLeft _)) (by decide +kernel)
theorem n05528 : Solved ⟨7,0x604124210a1907,3,0x0⟩ :=
  fork (s:=⟨7,0x604124210a1907,3,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n05519 : Solved ⟨6,0x4124210a1907,4,0x1000101140000000000000000⟩ :=
  fork (s:=⟨6,0x4124210a1907,4,0x1000101140000000000000000⟩) (includeChild 66 n05520 (includeChild 68 n05521 (includeChild 72 n05525 (includeChild 80 n05526 (includeChild 96 n05528 (noneLeft _)))))) (by decide +kernel)
theorem n05533 : Solved ⟨10,0x605048444224210a1907,0,0x0⟩ :=
  overfull 6 (by decide +kernel)
theorem n05532 : Solved ⟨9,0x5048444224210a1907,1,0x1000000000000000000000000⟩ :=
  fork (s:=⟨9,0x5048444224210a1907,1,0x1000000000000000000000000⟩) (includeChild 96 n05533 (noneLeft _)) (by decide +kernel)
theorem n05534 : Solved ⟨9,0x6048444224210a1907,1,0x0⟩ :=
  fork (s:=⟨9,0x6048444224210a1907,1,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n05531 : Solved ⟨8,0x48444224210a1907,2,0x1000100000000000000000000⟩ :=
  fork (s:=⟨8,0x48444224210a1907,2,0x1000100000000000000000000⟩) (includeChild 80 n05532 (includeChild 96 n05534 (noneLeft _))) (by decide +kernel)
theorem n05536 : Solved ⟨9,0x6050444224210a1907,1,0x0⟩ :=
  fork (s:=⟨9,0x6050444224210a1907,1,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n05535 : Solved ⟨8,0x50444224210a1907,2,0x1000000000000000000000000⟩ :=
  fork (s:=⟨8,0x50444224210a1907,2,0x1000000000000000000000000⟩) (includeChild 96 n05536 (noneLeft _)) (by decide +kernel)
theorem n05537 : Solved ⟨8,0x60444224210a1907,2,0x0⟩ :=
  fork (s:=⟨8,0x60444224210a1907,2,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n05530 : Solved ⟨7,0x444224210a1907,3,0x1000101000000000000000000⟩ :=
  fork (s:=⟨7,0x444224210a1907,3,0x1000101000000000000000000⟩) (includeChild 72 n05531 (includeChild 80 n05535 (includeChild 96 n05537 (noneLeft _)))) (by decide +kernel)
theorem n05540 : Solved ⟨9,0x6050484224210a1907,1,0x0⟩ :=
  fork (s:=⟨9,0x6050484224210a1907,1,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n05539 : Solved ⟨8,0x50484224210a1907,2,0x1000000000000000000000000⟩ :=
  fork (s:=⟨8,0x50484224210a1907,2,0x1000000000000000000000000⟩) (includeChild 96 n05540 (noneLeft _)) (by decide +kernel)
theorem n05541 : Solved ⟨8,0x60484224210a1907,2,0x0⟩ :=
  fork (s:=⟨8,0x60484224210a1907,2,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n05538 : Solved ⟨7,0x484224210a1907,3,0x1000100000000000000000000⟩ :=
  fork (s:=⟨7,0x484224210a1907,3,0x1000100000000000000000000⟩) (includeChild 80 n05539 (includeChild 96 n05541 (noneLeft _))) (by decide +kernel)
theorem n05543 : Solved ⟨8,0x60504224210a1907,2,0x0⟩ :=
  fork (s:=⟨8,0x60504224210a1907,2,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n05542 : Solved ⟨7,0x504224210a1907,3,0x1000000000000000000000000⟩ :=
  fork (s:=⟨7,0x504224210a1907,3,0x1000000000000000000000000⟩) (includeChild 96 n05543 (noneLeft _)) (by decide +kernel)
theorem n05544 : Solved ⟨7,0x604224210a1907,3,0x0⟩ :=
  fork (s:=⟨7,0x604224210a1907,3,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n05529 : Solved ⟨6,0x4224210a1907,4,0x1000101100000000000000000⟩ :=
  fork (s:=⟨6,0x4224210a1907,4,0x1000101100000000000000000⟩) (includeChild 68 n05530 (includeChild 72 n05538 (includeChild 80 n05542 (includeChild 96 n05544 (noneLeft _))))) (by decide +kernel)
theorem n05548 : Solved ⟨9,0x6050484424210a1907,1,0x0⟩ :=
  fork (s:=⟨9,0x6050484424210a1907,1,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n05547 : Solved ⟨8,0x50484424210a1907,2,0x1000000000000000000000000⟩ :=
  fork (s:=⟨8,0x50484424210a1907,2,0x1000000000000000000000000⟩) (includeChild 96 n05548 (noneLeft _)) (by decide +kernel)
theorem n05549 : Solved ⟨8,0x60484424210a1907,2,0x0⟩ :=
  fork (s:=⟨8,0x60484424210a1907,2,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n05546 : Solved ⟨7,0x484424210a1907,3,0x1000100000000000000000000⟩ :=
  fork (s:=⟨7,0x484424210a1907,3,0x1000100000000000000000000⟩) (includeChild 80 n05547 (includeChild 96 n05549 (noneLeft _))) (by decide +kernel)
theorem n05551 : Solved ⟨8,0x60504424210a1907,2,0x0⟩ :=
  fork (s:=⟨8,0x60504424210a1907,2,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n05550 : Solved ⟨7,0x504424210a1907,3,0x1000000000000000000000000⟩ :=
  fork (s:=⟨7,0x504424210a1907,3,0x1000000000000000000000000⟩) (includeChild 96 n05551 (noneLeft _)) (by decide +kernel)
theorem n05552 : Solved ⟨7,0x604424210a1907,3,0x0⟩ :=
  fork (s:=⟨7,0x604424210a1907,3,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n05545 : Solved ⟨6,0x4424210a1907,4,0x1000101000000000000000000⟩ :=
  fork (s:=⟨6,0x4424210a1907,4,0x1000101000000000000000000⟩) (includeChild 72 n05546 (includeChild 80 n05550 (includeChild 96 n05552 (noneLeft _)))) (by decide +kernel)
theorem n05555 : Solved ⟨8,0x60504824210a1907,2,0x0⟩ :=
  fork (s:=⟨8,0x60504824210a1907,2,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n05554 : Solved ⟨7,0x504824210a1907,3,0x1000000000000000000000000⟩ :=
  fork (s:=⟨7,0x504824210a1907,3,0x1000000000000000000000000⟩) (includeChild 96 n05555 (noneLeft _)) (by decide +kernel)
theorem n05556 : Solved ⟨7,0x604824210a1907,3,0x0⟩ :=
  fork (s:=⟨7,0x604824210a1907,3,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n05553 : Solved ⟨6,0x4824210a1907,4,0x1000100000000000000000000⟩ :=
  fork (s:=⟨6,0x4824210a1907,4,0x1000100000000000000000000⟩) (includeChild 80 n05554 (includeChild 96 n05556 (noneLeft _))) (by decide +kernel)
theorem n05558 : Solved ⟨7,0x605024210a1907,3,0x0⟩ :=
  fork (s:=⟨7,0x605024210a1907,3,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n05557 : Solved ⟨6,0x5024210a1907,4,0x1000000000000000000000000⟩ :=
  fork (s:=⟨6,0x5024210a1907,4,0x1000000000000000000000000⟩) (includeChild 96 n05558 (noneLeft _)) (by decide +kernel)
theorem n05559 : Solved ⟨6,0x6024210a1907,4,0x0⟩ :=
  fork (s:=⟨6,0x6024210a1907,4,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n05484 : Solved ⟨5,0x24210a1907,5,0x1000101160001010000000000⟩ :=
  fork (s:=⟨5,0x24210a1907,5,0x1000101160001010000000000⟩) (includeChild 40 n05485 (includeChild 48 n05486 (includeChild 65 n05519 (includeChild 66 n05529 (includeChild 68 n05545 (includeChild 72 n05553 (includeChild 80 n05557 (includeChild 96 n05559 (noneLeft _))))))))) (by decide +kernel)
theorem n05560 : Solved ⟨5,0x28210a1907,5,0x1000101160001000000000000⟩ :=
  smaller 0x43201 0x6521430 4 (by decide +kernel)
theorem n05561 : Solved ⟨5,0x30210a1907,5,0x1000101160000000000000000⟩ :=
  smaller 0x43201 0x6521430 4 (by decide +kernel)
theorem n05563 : Solved ⟨6,0x4241210a1907,4,0x1000101100000000000000000⟩ :=
  smaller 0x354210 0x5643210 4 (by decide +kernel)
theorem n05564 : Solved ⟨6,0x4441210a1907,4,0x1000101000000000000000000⟩ :=
  smaller 0x354210 0x5643210 4 (by decide +kernel)
theorem n05565 : Solved ⟨6,0x4841210a1907,4,0x1000100000000000000000000⟩ :=
  smaller 0x354210 0x5643210 4 (by decide +kernel)
theorem n05566 : Solved ⟨6,0x5041210a1907,4,0x1000000000000000000000000⟩ :=
  smaller 0x354210 0x5643210 4 (by decide +kernel)
theorem n05567 : Solved ⟨6,0x6041210a1907,4,0x0⟩ :=
  fork (s:=⟨6,0x6041210a1907,4,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n05562 : Solved ⟨5,0x41210a1907,5,0x1000101140000000000000000⟩ :=
  fork (s:=⟨5,0x41210a1907,5,0x1000101140000000000000000⟩) (includeChild 66 n05563 (includeChild 68 n05564 (includeChild 72 n05565 (includeChild 80 n05566 (includeChild 96 n05567 (noneLeft _)))))) (by decide +kernel)
theorem n05572 : Solved ⟨9,0x6050484442210a1907,1,0x0⟩ :=
  overfull 6 (by decide +kernel)
theorem n05571 : Solved ⟨8,0x50484442210a1907,2,0x1000000000000000000000000⟩ :=
  fork (s:=⟨8,0x50484442210a1907,2,0x1000000000000000000000000⟩) (includeChild 96 n05572 (noneLeft _)) (by decide +kernel)
theorem n05573 : Solved ⟨8,0x60484442210a1907,2,0x0⟩ :=
  fork (s:=⟨8,0x60484442210a1907,2,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n05570 : Solved ⟨7,0x484442210a1907,3,0x1000100000000000000000000⟩ :=
  fork (s:=⟨7,0x484442210a1907,3,0x1000100000000000000000000⟩) (includeChild 80 n05571 (includeChild 96 n05573 (noneLeft _))) (by decide +kernel)
theorem n05575 : Solved ⟨8,0x60504442210a1907,2,0x0⟩ :=
  fork (s:=⟨8,0x60504442210a1907,2,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n05574 : Solved ⟨7,0x504442210a1907,3,0x1000000000000000000000000⟩ :=
  fork (s:=⟨7,0x504442210a1907,3,0x1000000000000000000000000⟩) (includeChild 96 n05575 (noneLeft _)) (by decide +kernel)
theorem n05576 : Solved ⟨7,0x604442210a1907,3,0x0⟩ :=
  fork (s:=⟨7,0x604442210a1907,3,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n05569 : Solved ⟨6,0x4442210a1907,4,0x1000101000000000000000000⟩ :=
  fork (s:=⟨6,0x4442210a1907,4,0x1000101000000000000000000⟩) (includeChild 72 n05570 (includeChild 80 n05574 (includeChild 96 n05576 (noneLeft _)))) (by decide +kernel)
theorem n05578 : Solved ⟨7,0x504842210a1907,3,0x1000000000000000000000000⟩ :=
  smaller 0x4653201 0x6521430 5 (by decide +kernel)
theorem n05579 : Solved ⟨7,0x604842210a1907,3,0x0⟩ :=
  fork (s:=⟨7,0x604842210a1907,3,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n05577 : Solved ⟨6,0x4842210a1907,4,0x1000100000000000000000000⟩ :=
  fork (s:=⟨6,0x4842210a1907,4,0x1000100000000000000000000⟩) (includeChild 80 n05578 (includeChild 96 n05579 (noneLeft _))) (by decide +kernel)
theorem n05581 : Solved ⟨7,0x605042210a1907,3,0x0⟩ :=
  fork (s:=⟨7,0x605042210a1907,3,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n05580 : Solved ⟨6,0x5042210a1907,4,0x1000000000000000000000000⟩ :=
  fork (s:=⟨6,0x5042210a1907,4,0x1000000000000000000000000⟩) (includeChild 96 n05581 (noneLeft _)) (by decide +kernel)
theorem n05582 : Solved ⟨6,0x6042210a1907,4,0x0⟩ :=
  fork (s:=⟨6,0x6042210a1907,4,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n05568 : Solved ⟨5,0x42210a1907,5,0x1000101100000000000000000⟩ :=
  fork (s:=⟨5,0x42210a1907,5,0x1000101100000000000000000⟩) (includeChild 68 n05569 (includeChild 72 n05577 (includeChild 80 n05580 (includeChild 96 n05582 (noneLeft _))))) (by decide +kernel)
theorem n05584 : Solved ⟨6,0x4844210a1907,4,0x1000100000000000000000000⟩ :=
  smaller 0x453201 0x6521430 4 (by decide +kernel)
theorem n05586 : Solved ⟨7,0x605044210a1907,3,0x0⟩ :=
  fork (s:=⟨7,0x605044210a1907,3,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n05585 : Solved ⟨6,0x5044210a1907,4,0x1000000000000000000000000⟩ :=
  fork (s:=⟨6,0x5044210a1907,4,0x1000000000000000000000000⟩) (includeChild 96 n05586 (noneLeft _)) (by decide +kernel)
theorem n05587 : Solved ⟨6,0x6044210a1907,4,0x0⟩ :=
  fork (s:=⟨6,0x6044210a1907,4,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n05583 : Solved ⟨5,0x44210a1907,5,0x1000101000000000000000000⟩ :=
  fork (s:=⟨5,0x44210a1907,5,0x1000101000000000000000000⟩) (includeChild 72 n05584 (includeChild 80 n05585 (includeChild 96 n05587 (noneLeft _)))) (by decide +kernel)
theorem n05588 : Solved ⟨5,0x48210a1907,5,0x1000100000000000000000000⟩ :=
  smaller 0x43201 0x6521430 4 (by decide +kernel)
theorem n05589 : Solved ⟨5,0x50210a1907,5,0x1000000000000000000000000⟩ :=
  smaller 0x43201 0x6521430 4 (by decide +kernel)
theorem n05590 : Solved ⟨5,0x60210a1907,5,0x0⟩ :=
  fork (s:=⟨5,0x60210a1907,5,0x0⟩) (noneLeft _) (by decide +kernel)
end Prism.Frontier
end

section
set_option genInjectivity false
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 16384
namespace Prism.Frontier
theorem n05595 : Solved ⟨8,0x41302824220a1907,2,0x1000101140000000000000000⟩ :=
  smaller 0x65437210 0x5643210 3 (by decide +kernel)
theorem n05598 : Solved ⟨10,0x484442302824220a1907,0,0x1000100000000000000000000⟩ :=
  identify 1004 0xedbafc6879432510 0x4062153 (by decide +kernel)
theorem n05599 : Solved ⟨10,0x504442302824220a1907,0,0x1000000000000000000000000⟩ :=
  identify 913 0xbafcde8974526301 0x623451 (by decide +kernel)
theorem n05600 : Solved ⟨10,0x604442302824220a1907,0,0x0⟩ :=
  overfull 5 (by decide +kernel)
theorem n05597 : Solved ⟨9,0x4442302824220a1907,1,0x1000101000000000000000000⟩ :=
  fork (s:=⟨9,0x4442302824220a1907,1,0x1000101000000000000000000⟩) (includeChild 72 n05598 (includeChild 80 n05599 (includeChild 96 n05600 (noneLeft _)))) (by decide +kernel)
theorem n05602 : Solved ⟨10,0x504842302824220a1907,0,0x1000000000000000000000000⟩ :=
  smaller 0x7984365201 0x6521430 8 (by decide +kernel)
theorem n05603 : Solved ⟨10,0x604842302824220a1907,0,0x0⟩ :=
  overfull 5 (by decide +kernel)
theorem n05601 : Solved ⟨9,0x4842302824220a1907,1,0x1000100000000000000000000⟩ :=
  fork (s:=⟨9,0x4842302824220a1907,1,0x1000100000000000000000000⟩) (includeChild 80 n05602 (includeChild 96 n05603 (noneLeft _))) (by decide +kernel)
theorem n05605 : Solved ⟨10,0x605042302824220a1907,0,0x0⟩ :=
  overfull 5 (by decide +kernel)
theorem n05604 : Solved ⟨9,0x5042302824220a1907,1,0x1000000000000000000000000⟩ :=
  fork (s:=⟨9,0x5042302824220a1907,1,0x1000000000000000000000000⟩) (includeChild 96 n05605 (noneLeft _)) (by decide +kernel)
theorem n05606 : Solved ⟨9,0x6042302824220a1907,1,0x0⟩ :=
  overfull 5 (by decide +kernel)
theorem n05596 : Solved ⟨8,0x42302824220a1907,2,0x1000101100000000000000000⟩ :=
  fork (s:=⟨8,0x42302824220a1907,2,0x1000101100000000000000000⟩) (includeChild 68 n05597 (includeChild 72 n05601 (includeChild 80 n05604 (includeChild 96 n05606 (noneLeft _))))) (by decide +kernel)
theorem n05608 : Solved ⟨9,0x4844302824220a1907,1,0x1000100000000000000000000⟩ :=
  smaller 0x784365201 0x6521430 7 (by decide +kernel)
theorem n05610 : Solved ⟨10,0x605044302824220a1907,0,0x0⟩ :=
  overfull 5 (by decide +kernel)
theorem n05609 : Solved ⟨9,0x5044302824220a1907,1,0x1000000000000000000000000⟩ :=
  fork (s:=⟨9,0x5044302824220a1907,1,0x1000000000000000000000000⟩) (includeChild 96 n05610 (noneLeft _)) (by decide +kernel)
theorem n05611 : Solved ⟨9,0x6044302824220a1907,1,0x0⟩ :=
  overfull 5 (by decide +kernel)
theorem n05607 : Solved ⟨8,0x44302824220a1907,2,0x1000101000000000000000000⟩ :=
  fork (s:=⟨8,0x44302824220a1907,2,0x1000101000000000000000000⟩) (includeChild 72 n05608 (includeChild 80 n05609 (includeChild 96 n05611 (noneLeft _)))) (by decide +kernel)
theorem n05612 : Solved ⟨8,0x48302824220a1907,2,0x1000100000000000000000000⟩ :=
  smaller 0x74365201 0x6521430 7 (by decide +kernel)
theorem n05613 : Solved ⟨8,0x50302824220a1907,2,0x1000000000000000000000000⟩ :=
  smaller 0x74365201 0x6521430 7 (by decide +kernel)
theorem n05614 : Solved ⟨8,0x60302824220a1907,2,0x0⟩ :=
  overfull 5 (by decide +kernel)
theorem n05594 : Solved ⟨7,0x302824220a1907,3,0x1000101160000000000000000⟩ :=
  fork (s:=⟨7,0x302824220a1907,3,0x1000101160000000000000000⟩) (includeChild 65 n05595 (includeChild 66 n05596 (includeChild 68 n05607 (includeChild 72 n05612 (includeChild 80 n05613 (includeChild 96 n05614 (noneLeft _))))))) (by decide +kernel)
theorem n05615 : Solved ⟨7,0x412824220a1907,3,0x1000101140000000000000000⟩ :=
  smaller 0x5436210 0x5643210 3 (by decide +kernel)
theorem n05619 : Solved ⟨10,0x504844422824220a1907,0,0x1000000000000000000000000⟩ :=
  smaller 0x5439876210 0x5643210 6 (by decide +kernel)
theorem n05620 : Solved ⟨10,0x604844422824220a1907,0,0x0⟩ :=
  identify 977 0xfedbac4793568210 0x4025613 (by decide +kernel)
theorem n05618 : Solved ⟨9,0x4844422824220a1907,1,0x1000100000000000000000000⟩ :=
  fork (s:=⟨9,0x4844422824220a1907,1,0x1000100000000000000000000⟩) (includeChild 80 n05619 (includeChild 96 n05620 (noneLeft _))) (by decide +kernel)
theorem n05622 : Solved ⟨10,0x605044422824220a1907,0,0x0⟩ :=
  identify 1105 0xfebacd8475239610 0x4023516 (by decide +kernel)
theorem n05621 : Solved ⟨9,0x5044422824220a1907,1,0x1000000000000000000000000⟩ :=
  fork (s:=⟨9,0x5044422824220a1907,1,0x1000000000000000000000000⟩) (includeChild 96 n05622 (noneLeft _)) (by decide +kernel)
theorem n05623 : Solved ⟨9,0x6044422824220a1907,1,0x0⟩ :=
  fork (s:=⟨9,0x6044422824220a1907,1,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n05617 : Solved ⟨8,0x44422824220a1907,2,0x1000101000000000000000000⟩ :=
  fork (s:=⟨8,0x44422824220a1907,2,0x1000101000000000000000000⟩) (includeChild 72 n05618 (includeChild 80 n05621 (includeChild 96 n05623 (noneLeft _)))) (by decide +kernel)
theorem n05626 : Solved ⟨10,0x605048422824220a1907,0,0x0⟩ :=
  identify 897 0xfedcba8439562710 0x4205163 (by decide +kernel)
theorem n05625 : Solved ⟨9,0x5048422824220a1907,1,0x1000000000000000000000000⟩ :=
  fork (s:=⟨9,0x5048422824220a1907,1,0x1000000000000000000000000⟩) (includeChild 96 n05626 (noneLeft _)) (by decide +kernel)
theorem n05627 : Solved ⟨9,0x6048422824220a1907,1,0x0⟩ :=
  fork (s:=⟨9,0x6048422824220a1907,1,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n05624 : Solved ⟨8,0x48422824220a1907,2,0x1000100000000000000000000⟩ :=
  fork (s:=⟨8,0x48422824220a1907,2,0x1000100000000000000000000⟩) (includeChild 80 n05625 (includeChild 96 n05627 (noneLeft _))) (by decide +kernel)
theorem n05629 : Solved ⟨9,0x6050422824220a1907,1,0x0⟩ :=
  fork (s:=⟨9,0x6050422824220a1907,1,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n05628 : Solved ⟨8,0x50422824220a1907,2,0x1000000000000000000000000⟩ :=
  fork (s:=⟨8,0x50422824220a1907,2,0x1000000000000000000000000⟩) (includeChild 96 n05629 (noneLeft _)) (by decide +kernel)
theorem n05630 : Solved ⟨8,0x60422824220a1907,2,0x0⟩ :=
  fork (s:=⟨8,0x60422824220a1907,2,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n05616 : Solved ⟨7,0x422824220a1907,3,0x1000101100000000000000000⟩ :=
  fork (s:=⟨7,0x422824220a1907,3,0x1000101100000000000000000⟩) (includeChild 68 n05617 (includeChild 72 n05624 (includeChild 80 n05628 (includeChild 96 n05630 (noneLeft _))))) (by decide +kernel)
theorem n05634 : Solved ⟨10,0x605048442824220a1907,0,0x0⟩ :=
  identify 1012 0xfebacd8324695710 0x4012563 (by decide +kernel)
theorem n05633 : Solved ⟨9,0x5048442824220a1907,1,0x1000000000000000000000000⟩ :=
  fork (s:=⟨9,0x5048442824220a1907,1,0x1000000000000000000000000⟩) (includeChild 96 n05634 (noneLeft _)) (by decide +kernel)
theorem n05635 : Solved ⟨9,0x6048442824220a1907,1,0x0⟩ :=
  fork (s:=⟨9,0x6048442824220a1907,1,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n05632 : Solved ⟨8,0x48442824220a1907,2,0x1000100000000000000000000⟩ :=
  fork (s:=⟨8,0x48442824220a1907,2,0x1000100000000000000000000⟩) (includeChild 80 n05633 (includeChild 96 n05635 (noneLeft _))) (by decide +kernel)
theorem n05637 : Solved ⟨9,0x6050442824220a1907,1,0x0⟩ :=
  fork (s:=⟨9,0x6050442824220a1907,1,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n05636 : Solved ⟨8,0x50442824220a1907,2,0x1000000000000000000000000⟩ :=
  fork (s:=⟨8,0x50442824220a1907,2,0x1000000000000000000000000⟩) (includeChild 96 n05637 (noneLeft _)) (by decide +kernel)
theorem n05638 : Solved ⟨8,0x60442824220a1907,2,0x0⟩ :=
  fork (s:=⟨8,0x60442824220a1907,2,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n05631 : Solved ⟨7,0x442824220a1907,3,0x1000101000000000000000000⟩ :=
  fork (s:=⟨7,0x442824220a1907,3,0x1000101000000000000000000⟩) (includeChild 72 n05632 (includeChild 80 n05636 (includeChild 96 n05638 (noneLeft _)))) (by decide +kernel)
theorem n05641 : Solved ⟨9,0x6050482824220a1907,1,0x0⟩ :=
  fork (s:=⟨9,0x6050482824220a1907,1,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n05640 : Solved ⟨8,0x50482824220a1907,2,0x1000000000000000000000000⟩ :=
  fork (s:=⟨8,0x50482824220a1907,2,0x1000000000000000000000000⟩) (includeChild 96 n05641 (noneLeft _)) (by decide +kernel)
theorem n05642 : Solved ⟨8,0x60482824220a1907,2,0x0⟩ :=
  fork (s:=⟨8,0x60482824220a1907,2,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n05639 : Solved ⟨7,0x482824220a1907,3,0x1000100000000000000000000⟩ :=
  fork (s:=⟨7,0x482824220a1907,3,0x1000100000000000000000000⟩) (includeChild 80 n05640 (includeChild 96 n05642 (noneLeft _))) (by decide +kernel)
theorem n05644 : Solved ⟨8,0x60502824220a1907,2,0x0⟩ :=
  fork (s:=⟨8,0x60502824220a1907,2,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n05643 : Solved ⟨7,0x502824220a1907,3,0x1000000000000000000000000⟩ :=
  fork (s:=⟨7,0x502824220a1907,3,0x1000000000000000000000000⟩) (includeChild 96 n05644 (noneLeft _)) (by decide +kernel)
theorem n05645 : Solved ⟨7,0x602824220a1907,3,0x0⟩ :=
  fork (s:=⟨7,0x602824220a1907,3,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n05593 : Solved ⟨6,0x2824220a1907,4,0x1000101160001000000000000⟩ :=
  fork (s:=⟨6,0x2824220a1907,4,0x1000101160001000000000000⟩) (includeChild 48 n05594 (includeChild 65 n05615 (includeChild 66 n05616 (includeChild 68 n05631 (includeChild 72 n05639 (includeChild 80 n05643 (includeChild 96 n05645 (noneLeft _)))))))) (by decide +kernel)
theorem n05647 : Solved ⟨7,0x413024220a1907,3,0x1000101140000000000000000⟩ :=
  smaller 0x5436210 0x5643210 3 (by decide +kernel)
theorem n05650 : Solved ⟨9,0x4844423024220a1907,1,0x1000100000000000000000000⟩ :=
  smaller 0x543876210 0x5643210 5 (by decide +kernel)
theorem n05652 : Solved ⟨10,0x605044423024220a1907,0,0x0⟩ :=
  identify 1104 0xedbacf2748596310 0x3024651 (by decide +kernel)
theorem n05651 : Solved ⟨9,0x5044423024220a1907,1,0x1000000000000000000000000⟩ :=
  fork (s:=⟨9,0x5044423024220a1907,1,0x1000000000000000000000000⟩) (includeChild 96 n05652 (noneLeft _)) (by decide +kernel)
theorem n05653 : Solved ⟨9,0x6044423024220a1907,1,0x0⟩ :=
  fork (s:=⟨9,0x6044423024220a1907,1,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n05649 : Solved ⟨8,0x44423024220a1907,2,0x1000101000000000000000000⟩ :=
  fork (s:=⟨8,0x44423024220a1907,2,0x1000101000000000000000000⟩) (includeChild 72 n05650 (includeChild 80 n05651 (includeChild 96 n05653 (noneLeft _)))) (by decide +kernel)
theorem n05655 : Solved ⟨9,0x5048423024220a1907,1,0x1000000000000000000000000⟩ :=
  smaller 0x435687201 0x5621430 5 (by decide +kernel)
theorem n05656 : Solved ⟨9,0x6048423024220a1907,1,0x0⟩ :=
  fork (s:=⟨9,0x6048423024220a1907,1,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n05654 : Solved ⟨8,0x48423024220a1907,2,0x1000100000000000000000000⟩ :=
  fork (s:=⟨8,0x48423024220a1907,2,0x1000100000000000000000000⟩) (includeChild 80 n05655 (includeChild 96 n05656 (noneLeft _))) (by decide +kernel)
theorem n05658 : Solved ⟨9,0x6050423024220a1907,1,0x0⟩ :=
  fork (s:=⟨9,0x6050423024220a1907,1,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n05657 : Solved ⟨8,0x50423024220a1907,2,0x1000000000000000000000000⟩ :=
  fork (s:=⟨8,0x50423024220a1907,2,0x1000000000000000000000000⟩) (includeChild 96 n05658 (noneLeft _)) (by decide +kernel)
theorem n05659 : Solved ⟨8,0x60423024220a1907,2,0x0⟩ :=
  fork (s:=⟨8,0x60423024220a1907,2,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n05648 : Solved ⟨7,0x423024220a1907,3,0x1000101100000000000000000⟩ :=
  fork (s:=⟨7,0x423024220a1907,3,0x1000101100000000000000000⟩) (includeChild 68 n05649 (includeChild 72 n05654 (includeChild 80 n05657 (includeChild 96 n05659 (noneLeft _))))) (by decide +kernel)
theorem n05663 : Solved ⟨10,0x605048443024220a1907,0,0x0⟩ :=
  identify 1079 0xbadfec4658273901 0x243156 (by decide +kernel)
theorem n05662 : Solved ⟨9,0x5048443024220a1907,1,0x1000000000000000000000000⟩ :=
  fork (s:=⟨9,0x5048443024220a1907,1,0x1000000000000000000000000⟩) (includeChild 96 n05663 (noneLeft _)) (by decide +kernel)
theorem n05664 : Solved ⟨9,0x6048443024220a1907,1,0x0⟩ :=
  fork (s:=⟨9,0x6048443024220a1907,1,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n05661 : Solved ⟨8,0x48443024220a1907,2,0x1000100000000000000000000⟩ :=
  fork (s:=⟨8,0x48443024220a1907,2,0x1000100000000000000000000⟩) (includeChild 80 n05662 (includeChild 96 n05664 (noneLeft _))) (by decide +kernel)
theorem n05666 : Solved ⟨9,0x6050443024220a1907,1,0x0⟩ :=
  fork (s:=⟨9,0x6050443024220a1907,1,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n05665 : Solved ⟨8,0x50443024220a1907,2,0x1000000000000000000000000⟩ :=
  fork (s:=⟨8,0x50443024220a1907,2,0x1000000000000000000000000⟩) (includeChild 96 n05666 (noneLeft _)) (by decide +kernel)
theorem n05667 : Solved ⟨8,0x60443024220a1907,2,0x0⟩ :=
  fork (s:=⟨8,0x60443024220a1907,2,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n05660 : Solved ⟨7,0x443024220a1907,3,0x1000101000000000000000000⟩ :=
  fork (s:=⟨7,0x443024220a1907,3,0x1000101000000000000000000⟩) (includeChild 72 n05661 (includeChild 80 n05665 (includeChild 96 n05667 (noneLeft _)))) (by decide +kernel)
theorem n05670 : Solved ⟨9,0x6050483024220a1907,1,0x0⟩ :=
  fork (s:=⟨9,0x6050483024220a1907,1,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n05669 : Solved ⟨8,0x50483024220a1907,2,0x1000000000000000000000000⟩ :=
  fork (s:=⟨8,0x50483024220a1907,2,0x1000000000000000000000000⟩) (includeChild 96 n05670 (noneLeft _)) (by decide +kernel)
theorem n05671 : Solved ⟨8,0x60483024220a1907,2,0x0⟩ :=
  fork (s:=⟨8,0x60483024220a1907,2,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n05668 : Solved ⟨7,0x483024220a1907,3,0x1000100000000000000000000⟩ :=
  fork (s:=⟨7,0x483024220a1907,3,0x1000100000000000000000000⟩) (includeChild 80 n05669 (includeChild 96 n05671 (noneLeft _))) (by decide +kernel)
theorem n05673 : Solved ⟨8,0x60503024220a1907,2,0x0⟩ :=
  fork (s:=⟨8,0x60503024220a1907,2,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n05672 : Solved ⟨7,0x503024220a1907,3,0x1000000000000000000000000⟩ :=
  fork (s:=⟨7,0x503024220a1907,3,0x1000000000000000000000000⟩) (includeChild 96 n05673 (noneLeft _)) (by decide +kernel)
theorem n05674 : Solved ⟨7,0x603024220a1907,3,0x0⟩ :=
  fork (s:=⟨7,0x603024220a1907,3,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n05646 : Solved ⟨6,0x3024220a1907,4,0x1000101160000000000000000⟩ :=
  fork (s:=⟨6,0x3024220a1907,4,0x1000101160000000000000000⟩) (includeChild 65 n05647 (includeChild 66 n05648 (includeChild 68 n05660 (includeChild 72 n05668 (includeChild 80 n05672 (includeChild 96 n05674 (noneLeft _))))))) (by decide +kernel)
theorem n05675 : Solved ⟨6,0x4124220a1907,4,0x1000101140000000000000000⟩ :=
  smaller 0x435210 0x5643210 3 (by decide +kernel)
theorem n05678 : Solved ⟨8,0x48444224220a1907,2,0x1000100000000000000000000⟩ :=
  smaller 0x43765210 0x5643210 5 (by decide +kernel)
theorem n05679 : Solved ⟨8,0x50444224220a1907,2,0x1000000000000000000000000⟩ :=
  smaller 0x43765210 0x5643210 5 (by decide +kernel)
theorem n05680 : Solved ⟨8,0x60444224220a1907,2,0x0⟩ :=
  fork (s:=⟨8,0x60444224220a1907,2,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n05677 : Solved ⟨7,0x444224220a1907,3,0x1000101000000000000000000⟩ :=
  fork (s:=⟨7,0x444224220a1907,3,0x1000101000000000000000000⟩) (includeChild 72 n05678 (includeChild 80 n05679 (includeChild 96 n05680 (noneLeft _)))) (by decide +kernel)
theorem n05682 : Solved ⟨8,0x50484224220a1907,2,0x1000000000000000000000000⟩ :=
  smaller 0x43576201 0x5621430 5 (by decide +kernel)
theorem n05683 : Solved ⟨8,0x60484224220a1907,2,0x0⟩ :=
  fork (s:=⟨8,0x60484224220a1907,2,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n05681 : Solved ⟨7,0x484224220a1907,3,0x1000100000000000000000000⟩ :=
  fork (s:=⟨7,0x484224220a1907,3,0x1000100000000000000000000⟩) (includeChild 80 n05682 (includeChild 96 n05683 (noneLeft _))) (by decide +kernel)
theorem n05685 : Solved ⟨8,0x60504224220a1907,2,0x0⟩ :=
  fork (s:=⟨8,0x60504224220a1907,2,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n05684 : Solved ⟨7,0x504224220a1907,3,0x1000000000000000000000000⟩ :=
  fork (s:=⟨7,0x504224220a1907,3,0x1000000000000000000000000⟩) (includeChild 96 n05685 (noneLeft _)) (by decide +kernel)
theorem n05686 : Solved ⟨7,0x604224220a1907,3,0x0⟩ :=
  fork (s:=⟨7,0x604224220a1907,3,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n05676 : Solved ⟨6,0x4224220a1907,4,0x1000101100000000000000000⟩ :=
  fork (s:=⟨6,0x4224220a1907,4,0x1000101100000000000000000⟩) (includeChild 68 n05677 (includeChild 72 n05681 (includeChild 80 n05684 (includeChild 96 n05686 (noneLeft _))))) (by decide +kernel)
theorem n05689 : Solved ⟨8,0x50484424220a1907,2,0x1000000000000000000000000⟩ :=
  smaller 0x43576201 0x5621430 5 (by decide +kernel)
theorem n05690 : Solved ⟨8,0x60484424220a1907,2,0x0⟩ :=
  fork (s:=⟨8,0x60484424220a1907,2,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n05688 : Solved ⟨7,0x484424220a1907,3,0x1000100000000000000000000⟩ :=
  fork (s:=⟨7,0x484424220a1907,3,0x1000100000000000000000000⟩) (includeChild 80 n05689 (includeChild 96 n05690 (noneLeft _))) (by decide +kernel)
theorem n05692 : Solved ⟨8,0x60504424220a1907,2,0x0⟩ :=
  fork (s:=⟨8,0x60504424220a1907,2,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n05691 : Solved ⟨7,0x504424220a1907,3,0x1000000000000000000000000⟩ :=
  fork (s:=⟨7,0x504424220a1907,3,0x1000000000000000000000000⟩) (includeChild 96 n05692 (noneLeft _)) (by decide +kernel)
theorem n05693 : Solved ⟨7,0x604424220a1907,3,0x0⟩ :=
  fork (s:=⟨7,0x604424220a1907,3,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n05687 : Solved ⟨6,0x4424220a1907,4,0x1000101000000000000000000⟩ :=
  fork (s:=⟨6,0x4424220a1907,4,0x1000101000000000000000000⟩) (includeChild 72 n05688 (includeChild 80 n05691 (includeChild 96 n05693 (noneLeft _)))) (by decide +kernel)
theorem n05696 : Solved ⟨8,0x60504824220a1907,2,0x0⟩ :=
  fork (s:=⟨8,0x60504824220a1907,2,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n05695 : Solved ⟨7,0x504824220a1907,3,0x1000000000000000000000000⟩ :=
  fork (s:=⟨7,0x504824220a1907,3,0x1000000000000000000000000⟩) (includeChild 96 n05696 (noneLeft _)) (by decide +kernel)
theorem n05697 : Solved ⟨7,0x604824220a1907,3,0x0⟩ :=
  fork (s:=⟨7,0x604824220a1907,3,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n05694 : Solved ⟨6,0x4824220a1907,4,0x1000100000000000000000000⟩ :=
  fork (s:=⟨6,0x4824220a1907,4,0x1000100000000000000000000⟩) (includeChild 80 n05695 (includeChild 96 n05697 (noneLeft _))) (by decide +kernel)
theorem n05699 : Solved ⟨7,0x605024220a1907,3,0x0⟩ :=
  fork (s:=⟨7,0x605024220a1907,3,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n05698 : Solved ⟨6,0x5024220a1907,4,0x1000000000000000000000000⟩ :=
  fork (s:=⟨6,0x5024220a1907,4,0x1000000000000000000000000⟩) (includeChild 96 n05699 (noneLeft _)) (by decide +kernel)
theorem n05700 : Solved ⟨6,0x6024220a1907,4,0x0⟩ :=
  fork (s:=⟨6,0x6024220a1907,4,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n05592 : Solved ⟨5,0x24220a1907,5,0x1000101160001010000000000⟩ :=
  fork (s:=⟨5,0x24220a1907,5,0x1000101160001010000000000⟩) (includeChild 40 n05593 (includeChild 48 n05646 (includeChild 65 n05675 (includeChild 66 n05676 (includeChild 68 n05687 (includeChild 72 n05694 (includeChild 80 n05698 (includeChild 96 n05700 (noneLeft _))))))))) (by decide +kernel)
theorem n05702 : Solved ⟨6,0x3028220a1907,4,0x1000101160000000000000000⟩ :=
  smaller 0x354201 0x6521430 4 (by decide +kernel)
theorem n05703 : Solved ⟨6,0x4128220a1907,4,0x1000101140000000000000000⟩ :=
  smaller 0x435210 0x5643210 3 (by decide +kernel)
theorem n05705 : Solved ⟨7,0x444228220a1907,3,0x1000101000000000000000000⟩ :=
  smaller 0x4365210 0x5643210 4 (by decide +kernel)
theorem n05707 : Solved ⟨8,0x50484228220a1907,2,0x1000000000000000000000000⟩ :=
  smaller 0x43765210 0x5643210 5 (by decide +kernel)
theorem n05708 : Solved ⟨8,0x60484228220a1907,2,0x0⟩ :=
  fork (s:=⟨8,0x60484228220a1907,2,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n05706 : Solved ⟨7,0x484228220a1907,3,0x1000100000000000000000000⟩ :=
  fork (s:=⟨7,0x484228220a1907,3,0x1000100000000000000000000⟩) (includeChild 80 n05707 (includeChild 96 n05708 (noneLeft _))) (by decide +kernel)
theorem n05710 : Solved ⟨8,0x60504228220a1907,2,0x0⟩ :=
  fork (s:=⟨8,0x60504228220a1907,2,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n05709 : Solved ⟨7,0x504228220a1907,3,0x1000000000000000000000000⟩ :=
  fork (s:=⟨7,0x504228220a1907,3,0x1000000000000000000000000⟩) (includeChild 96 n05710 (noneLeft _)) (by decide +kernel)
theorem n05711 : Solved ⟨7,0x604228220a1907,3,0x0⟩ :=
  fork (s:=⟨7,0x604228220a1907,3,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n05704 : Solved ⟨6,0x4228220a1907,4,0x1000101100000000000000000⟩ :=
  fork (s:=⟨6,0x4228220a1907,4,0x1000101100000000000000000⟩) (includeChild 68 n05705 (includeChild 72 n05706 (includeChild 80 n05709 (includeChild 96 n05711 (noneLeft _))))) (by decide +kernel)
theorem n05713 : Solved ⟨7,0x484428220a1907,3,0x1000100000000000000000000⟩ :=
  smaller 0x5634201 0x6521430 5 (by decide +kernel)
theorem n05715 : Solved ⟨8,0x60504428220a1907,2,0x0⟩ :=
  fork (s:=⟨8,0x60504428220a1907,2,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n05714 : Solved ⟨7,0x504428220a1907,3,0x1000000000000000000000000⟩ :=
  fork (s:=⟨7,0x504428220a1907,3,0x1000000000000000000000000⟩) (includeChild 96 n05715 (noneLeft _)) (by decide +kernel)
theorem n05716 : Solved ⟨7,0x604428220a1907,3,0x0⟩ :=
  fork (s:=⟨7,0x604428220a1907,3,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n05712 : Solved ⟨6,0x4428220a1907,4,0x1000101000000000000000000⟩ :=
  fork (s:=⟨6,0x4428220a1907,4,0x1000101000000000000000000⟩) (includeChild 72 n05713 (includeChild 80 n05714 (includeChild 96 n05716 (noneLeft _)))) (by decide +kernel)
theorem n05717 : Solved ⟨6,0x4828220a1907,4,0x1000100000000000000000000⟩ :=
  smaller 0x534201 0x6521430 5 (by decide +kernel)
theorem n05718 : Solved ⟨6,0x5028220a1907,4,0x1000000000000000000000000⟩ :=
  smaller 0x534201 0x6521430 5 (by decide +kernel)
theorem n05719 : Solved ⟨6,0x6028220a1907,4,0x0⟩ :=
  fork (s:=⟨6,0x6028220a1907,4,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n05701 : Solved ⟨5,0x28220a1907,5,0x1000101160001000000000000⟩ :=
  fork (s:=⟨5,0x28220a1907,5,0x1000101160001000000000000⟩) (includeChild 48 n05702 (includeChild 65 n05703 (includeChild 66 n05704 (includeChild 68 n05712 (includeChild 72 n05717 (includeChild 80 n05718 (includeChild 96 n05719 (noneLeft _)))))))) (by decide +kernel)
theorem n05721 : Solved ⟨6,0x4130220a1907,4,0x1000101140000000000000000⟩ :=
  smaller 0x435210 0x5643210 3 (by decide +kernel)
theorem n05723 : Solved ⟨7,0x444230220a1907,3,0x1000101000000000000000000⟩ :=
  smaller 0x4365210 0x5643210 4 (by decide +kernel)
theorem n05724 : Solved ⟨7,0x484230220a1907,3,0x1000100000000000000000000⟩ :=
  smaller 0x4365210 0x5643210 4 (by decide +kernel)
theorem n05726 : Solved ⟨8,0x60504230220a1907,2,0x0⟩ :=
  fork (s:=⟨8,0x60504230220a1907,2,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n05725 : Solved ⟨7,0x504230220a1907,3,0x1000000000000000000000000⟩ :=
  fork (s:=⟨7,0x504230220a1907,3,0x1000000000000000000000000⟩) (includeChild 96 n05726 (noneLeft _)) (by decide +kernel)
theorem n05727 : Solved ⟨7,0x604230220a1907,3,0x0⟩ :=
  fork (s:=⟨7,0x604230220a1907,3,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n05722 : Solved ⟨6,0x4230220a1907,4,0x1000101100000000000000000⟩ :=
  fork (s:=⟨6,0x4230220a1907,4,0x1000101100000000000000000⟩) (includeChild 68 n05723 (includeChild 72 n05724 (includeChild 80 n05725 (includeChild 96 n05727 (noneLeft _))))) (by decide +kernel)
theorem n05730 : Solved ⟨8,0x50484430220a1907,2,0x1000000000000000000000000⟩ :=
  smaller 0x34576201 0x5621430 4 (by decide +kernel)
theorem n05731 : Solved ⟨8,0x60484430220a1907,2,0x0⟩ :=
  fork (s:=⟨8,0x60484430220a1907,2,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n05729 : Solved ⟨7,0x484430220a1907,3,0x1000100000000000000000000⟩ :=
  fork (s:=⟨7,0x484430220a1907,3,0x1000100000000000000000000⟩) (includeChild 80 n05730 (includeChild 96 n05731 (noneLeft _))) (by decide +kernel)
theorem n05733 : Solved ⟨8,0x60504430220a1907,2,0x0⟩ :=
  fork (s:=⟨8,0x60504430220a1907,2,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n05732 : Solved ⟨7,0x504430220a1907,3,0x1000000000000000000000000⟩ :=
  fork (s:=⟨7,0x504430220a1907,3,0x1000000000000000000000000⟩) (includeChild 96 n05733 (noneLeft _)) (by decide +kernel)
theorem n05734 : Solved ⟨7,0x604430220a1907,3,0x0⟩ :=
  fork (s:=⟨7,0x604430220a1907,3,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n05728 : Solved ⟨6,0x4430220a1907,4,0x1000101000000000000000000⟩ :=
  fork (s:=⟨6,0x4430220a1907,4,0x1000101000000000000000000⟩) (includeChild 72 n05729 (includeChild 80 n05732 (includeChild 96 n05734 (noneLeft _)))) (by decide +kernel)
theorem n05736 : Solved ⟨7,0x504830220a1907,3,0x1000000000000000000000000⟩ :=
  smaller 0x3465201 0x5621430 4 (by decide +kernel)
theorem n05737 : Solved ⟨7,0x604830220a1907,3,0x0⟩ :=
  fork (s:=⟨7,0x604830220a1907,3,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n05735 : Solved ⟨6,0x4830220a1907,4,0x1000100000000000000000000⟩ :=
  fork (s:=⟨6,0x4830220a1907,4,0x1000100000000000000000000⟩) (includeChild 80 n05736 (includeChild 96 n05737 (noneLeft _))) (by decide +kernel)
theorem n05739 : Solved ⟨7,0x605030220a1907,3,0x0⟩ :=
  fork (s:=⟨7,0x605030220a1907,3,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n05738 : Solved ⟨6,0x5030220a1907,4,0x1000000000000000000000000⟩ :=
  fork (s:=⟨6,0x5030220a1907,4,0x1000000000000000000000000⟩) (includeChild 96 n05739 (noneLeft _)) (by decide +kernel)
theorem n05740 : Solved ⟨6,0x6030220a1907,4,0x0⟩ :=
  fork (s:=⟨6,0x6030220a1907,4,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n05720 : Solved ⟨5,0x30220a1907,5,0x1000101160000000000000000⟩ :=
  fork (s:=⟨5,0x30220a1907,5,0x1000101160000000000000000⟩) (includeChild 65 n05721 (includeChild 66 n05722 (includeChild 68 n05728 (includeChild 72 n05735 (includeChild 80 n05738 (includeChild 96 n05740 (noneLeft _))))))) (by decide +kernel)
theorem n05741 : Solved ⟨5,0x41220a1907,5,0x1000101140000000000000000⟩ :=
  smaller 0x34210 0x5643210 3 (by decide +kernel)
theorem n05743 : Solved ⟨6,0x4442220a1907,4,0x1000101000000000000000000⟩ :=
  smaller 0x354210 0x5643210 4 (by decide +kernel)
theorem n05744 : Solved ⟨6,0x4842220a1907,4,0x1000100000000000000000000⟩ :=
  smaller 0x354210 0x5643210 4 (by decide +kernel)
theorem n05745 : Solved ⟨6,0x5042220a1907,4,0x1000000000000000000000000⟩ :=
  smaller 0x354210 0x5643210 4 (by decide +kernel)
theorem n05746 : Solved ⟨6,0x6042220a1907,4,0x0⟩ :=
  fork (s:=⟨6,0x6042220a1907,4,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n05742 : Solved ⟨5,0x42220a1907,5,0x1000101100000000000000000⟩ :=
  fork (s:=⟨5,0x42220a1907,5,0x1000101100000000000000000⟩) (includeChild 68 n05743 (includeChild 72 n05744 (includeChild 80 n05745 (includeChild 96 n05746 (noneLeft _))))) (by decide +kernel)
theorem n05748 : Solved ⟨6,0x4844220a1907,4,0x1000100000000000000000000⟩ :=
  smaller 0x345201 0x5621430 4 (by decide +kernel)
theorem n05750 : Solved ⟨7,0x605044220a1907,3,0x0⟩ :=
  fork (s:=⟨7,0x605044220a1907,3,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n05749 : Solved ⟨6,0x5044220a1907,4,0x1000000000000000000000000⟩ :=
  fork (s:=⟨6,0x5044220a1907,4,0x1000000000000000000000000⟩) (includeChild 96 n05750 (noneLeft _)) (by decide +kernel)
theorem n05751 : Solved ⟨6,0x6044220a1907,4,0x0⟩ :=
  fork (s:=⟨6,0x6044220a1907,4,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n05747 : Solved ⟨5,0x44220a1907,5,0x1000101000000000000000000⟩ :=
  fork (s:=⟨5,0x44220a1907,5,0x1000101000000000000000000⟩) (includeChild 72 n05748 (includeChild 80 n05749 (includeChild 96 n05751 (noneLeft _)))) (by decide +kernel)
theorem n05753 : Solved ⟨6,0x5048220a1907,4,0x1000000000000000000000000⟩ :=
  smaller 0x354201 0x5621430 4 (by decide +kernel)
theorem n05754 : Solved ⟨6,0x6048220a1907,4,0x0⟩ :=
  fork (s:=⟨6,0x6048220a1907,4,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n05752 : Solved ⟨5,0x48220a1907,5,0x1000100000000000000000000⟩ :=
  fork (s:=⟨5,0x48220a1907,5,0x1000100000000000000000000⟩) (includeChild 80 n05753 (includeChild 96 n05754 (noneLeft _))) (by decide +kernel)
theorem n05756 : Solved ⟨6,0x6050220a1907,4,0x0⟩ :=
  fork (s:=⟨6,0x6050220a1907,4,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n05755 : Solved ⟨5,0x50220a1907,5,0x1000000000000000000000000⟩ :=
  fork (s:=⟨5,0x50220a1907,5,0x1000000000000000000000000⟩) (includeChild 96 n05756 (noneLeft _)) (by decide +kernel)
theorem n05757 : Solved ⟨5,0x60220a1907,5,0x0⟩ :=
  fork (s:=⟨5,0x60220a1907,5,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n05591 : Solved ⟨4,0x220a1907,6,0x1000101160001011000000000⟩ :=
  fork (s:=⟨4,0x220a1907,6,0x1000101160001011000000000⟩) (includeChild 36 n05592 (includeChild 40 n05701 (includeChild 48 n05720 (includeChild 65 n05741 (includeChild 66 n05742 (includeChild 68 n05747 (includeChild 72 n05752 (includeChild 80 n05755 (includeChild 96 n05757 (noneLeft _)))))))))) (by decide +kernel)
theorem n05759 : Solved ⟨5,0x28240a1907,5,0x1000101160001000000000000⟩ :=
  smaller 0x34201 0x6521430 3 (by decide +kernel)
theorem n05761 : Solved ⟨6,0x4130240a1907,4,0x1000101140000000000000000⟩ :=
  smaller 0x435210 0x5643210 3 (by decide +kernel)
theorem n05762 : Solved ⟨6,0x4230240a1907,4,0x1000101100000000000000000⟩ :=
  smaller 0x435210 0x5643210 3 (by decide +kernel)
theorem n05764 : Solved ⟨7,0x484430240a1907,3,0x1000100000000000000000000⟩ :=
  smaller 0x4365210 0x5643210 4 (by decide +kernel)
theorem n05766 : Solved ⟨8,0x60504430240a1907,2,0x0⟩ :=
  fork (s:=⟨8,0x60504430240a1907,2,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n05765 : Solved ⟨7,0x504430240a1907,3,0x1000000000000000000000000⟩ :=
  fork (s:=⟨7,0x504430240a1907,3,0x1000000000000000000000000⟩) (includeChild 96 n05766 (noneLeft _)) (by decide +kernel)
theorem n05767 : Solved ⟨7,0x604430240a1907,3,0x0⟩ :=
  fork (s:=⟨7,0x604430240a1907,3,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n05763 : Solved ⟨6,0x4430240a1907,4,0x1000101000000000000000000⟩ :=
  fork (s:=⟨6,0x4430240a1907,4,0x1000101000000000000000000⟩) (includeChild 72 n05764 (includeChild 80 n05765 (includeChild 96 n05767 (noneLeft _)))) (by decide +kernel)
theorem n05768 : Solved ⟨6,0x4830240a1907,4,0x1000100000000000000000000⟩ :=
  smaller 0x534201 0x6521430 5 (by decide +kernel)
theorem n05769 : Solved ⟨6,0x5030240a1907,4,0x1000000000000000000000000⟩ :=
  smaller 0x534201 0x6521430 5 (by decide +kernel)
theorem n05770 : Solved ⟨6,0x6030240a1907,4,0x0⟩ :=
  fork (s:=⟨6,0x6030240a1907,4,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n05760 : Solved ⟨5,0x30240a1907,5,0x1000101160000000000000000⟩ :=
  fork (s:=⟨5,0x30240a1907,5,0x1000101160000000000000000⟩) (includeChild 65 n05761 (includeChild 66 n05762 (includeChild 68 n05763 (includeChild 72 n05768 (includeChild 80 n05769 (includeChild 96 n05770 (noneLeft _))))))) (by decide +kernel)
theorem n05771 : Solved ⟨5,0x41240a1907,5,0x1000101140000000000000000⟩ :=
  smaller 0x34210 0x5643210 3 (by decide +kernel)
theorem n05772 : Solved ⟨5,0x42240a1907,5,0x1000101100000000000000000⟩ :=
  smaller 0x34210 0x5643210 3 (by decide +kernel)
theorem n05774 : Solved ⟨6,0x4844240a1907,4,0x1000100000000000000000000⟩ :=
  smaller 0x354210 0x5643210 4 (by decide +kernel)
theorem n05775 : Solved ⟨6,0x5044240a1907,4,0x1000000000000000000000000⟩ :=
  smaller 0x354210 0x5643210 4 (by decide +kernel)
theorem n05776 : Solved ⟨6,0x6044240a1907,4,0x0⟩ :=
  fork (s:=⟨6,0x6044240a1907,4,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n05773 : Solved ⟨5,0x44240a1907,5,0x1000101000000000000000000⟩ :=
  fork (s:=⟨5,0x44240a1907,5,0x1000101000000000000000000⟩) (includeChild 72 n05774 (includeChild 80 n05775 (includeChild 96 n05776 (noneLeft _)))) (by decide +kernel)
theorem n05777 : Solved ⟨5,0x48240a1907,5,0x1000100000000000000000000⟩ :=
  smaller 0x34201 0x5621430 3 (by decide +kernel)
theorem n05779 : Solved ⟨6,0x6050240a1907,4,0x0⟩ :=
  fork (s:=⟨6,0x6050240a1907,4,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n05778 : Solved ⟨5,0x50240a1907,5,0x1000000000000000000000000⟩ :=
  fork (s:=⟨5,0x50240a1907,5,0x1000000000000000000000000⟩) (includeChild 96 n05779 (noneLeft _)) (by decide +kernel)
theorem n05780 : Solved ⟨5,0x60240a1907,5,0x0⟩ :=
  fork (s:=⟨5,0x60240a1907,5,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n05758 : Solved ⟨4,0x240a1907,6,0x1000101160001010000000000⟩ :=
  fork (s:=⟨4,0x240a1907,6,0x1000101160001010000000000⟩) (includeChild 40 n05759 (includeChild 48 n05760 (includeChild 65 n05771 (includeChild 66 n05772 (includeChild 68 n05773 (includeChild 72 n05777 (includeChild 80 n05778 (includeChild 96 n05780 (noneLeft _))))))))) (by decide +kernel)
theorem n05781 : Solved ⟨4,0x280a1907,6,0x1000101160001000000000000⟩ :=
  smaller 0x3201 0x6521430 3 (by decide +kernel)
theorem n05782 : Solved ⟨4,0x300a1907,6,0x1000101160000000000000000⟩ :=
  smaller 0x3201 0x6521430 3 (by decide +kernel)
theorem n05783 : Solved ⟨4,0x410a1907,6,0x1000101140000000000000000⟩ :=
  smaller 0x3210 0x5643210 3 (by decide +kernel)
theorem n05784 : Solved ⟨4,0x420a1907,6,0x1000101100000000000000000⟩ :=
  smaller 0x3210 0x5643210 3 (by decide +kernel)
theorem n05785 : Solved ⟨4,0x440a1907,6,0x1000101000000000000000000⟩ :=
  smaller 0x3210 0x5643210 3 (by decide +kernel)
theorem n05786 : Solved ⟨4,0x480a1907,6,0x1000100000000000000000000⟩ :=
  smaller 0x3210 0x5643210 3 (by decide +kernel)
theorem n05787 : Solved ⟨4,0x500a1907,6,0x1000000000000000000000000⟩ :=
  smaller 0x3210 0x5643210 3 (by decide +kernel)
theorem n05788 : Solved ⟨4,0x600a1907,6,0x0⟩ :=
  fork (s:=⟨4,0x600a1907,6,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n05789 : Solved ⟨3,0xc1907,7,0x1000101160001011600140000⟩ :=
  smaller 0x210 0x6543120 2 (by decide +kernel)
theorem n05790 : Solved ⟨3,0x121907,7,0x1000101160001011600100000⟩ :=
  smaller 0x210 0x6534210 2 (by decide +kernel)
theorem n05791 : Solved ⟨3,0x141907,7,0x1000101160001011600000000⟩ :=
  smaller 0x210 0x6534210 2 (by decide +kernel)
theorem n05796 : Solved ⟨7,0x30282422211907,3,0x1000101160000000000000000⟩ :=
  overfull 5 (by decide +kernel)
theorem n05800 : Solved ⟨10,0x48444241282422211907,0,0x1000100000000000000000000⟩ :=
  identify 700 0xfedbac4837592610 0x4213560 (by decide +kernel)
theorem n05801 : Solved ⟨10,0x50444241282422211907,0,0x1000000000000000000000000⟩ :=
  identify 988 0xfedcba9548372610 0x4321560 (by decide +kernel)
theorem n05802 : Solved ⟨10,0x60444241282422211907,0,0x0⟩ :=
  overfull 5 (by decide +kernel)
theorem n05799 : Solved ⟨9,0x444241282422211907,1,0x1000101000000000000000000⟩ :=
  fork (s:=⟨9,0x444241282422211907,1,0x1000101000000000000000000⟩) (includeChild 72 n05800 (includeChild 80 n05801 (includeChild 96 n05802 (noneLeft _)))) (by decide +kernel)
theorem n05804 : Solved ⟨10,0x50484241282422211907,0,0x1000000000000000000000000⟩ :=
  identify 731 0xcbfeda4985736201 0x2431650 (by decide +kernel)
theorem n05805 : Solved ⟨10,0x60484241282422211907,0,0x0⟩ :=
  overfull 5 (by decide +kernel)
theorem n05803 : Solved ⟨9,0x484241282422211907,1,0x1000100000000000000000000⟩ :=
  fork (s:=⟨9,0x484241282422211907,1,0x1000100000000000000000000⟩) (includeChild 80 n05804 (includeChild 96 n05805 (noneLeft _))) (by decide +kernel)
theorem n05807 : Solved ⟨10,0x60504241282422211907,0,0x0⟩ :=
  overfull 5 (by decide +kernel)
theorem n05806 : Solved ⟨9,0x504241282422211907,1,0x1000000000000000000000000⟩ :=
  fork (s:=⟨9,0x504241282422211907,1,0x1000000000000000000000000⟩) (includeChild 96 n05807 (noneLeft _)) (by decide +kernel)
theorem n05808 : Solved ⟨9,0x604241282422211907,1,0x0⟩ :=
  overfull 5 (by decide +kernel)
theorem n05798 : Solved ⟨8,0x4241282422211907,2,0x1000101100000000000000000⟩ :=
  fork (s:=⟨8,0x4241282422211907,2,0x1000101100000000000000000⟩) (includeChild 68 n05799 (includeChild 72 n05803 (includeChild 80 n05806 (includeChild 96 n05808 (noneLeft _))))) (by decide +kernel)
theorem n05809 : Solved ⟨8,0x4441282422211907,2,0x1000101000000000000000000⟩ :=
  smaller 0x76534210 0x6543120 7 (by decide +kernel)
theorem n05812 : Solved ⟨10,0x60504841282422211907,0,0x0⟩ :=
  overfull 5 (by decide +kernel)
theorem n05811 : Solved ⟨9,0x504841282422211907,1,0x1000000000000000000000000⟩ :=
  fork (s:=⟨9,0x504841282422211907,1,0x1000000000000000000000000⟩) (includeChild 96 n05812 (noneLeft _)) (by decide +kernel)
theorem n05813 : Solved ⟨9,0x604841282422211907,1,0x0⟩ :=
  overfull 5 (by decide +kernel)
theorem n05810 : Solved ⟨8,0x4841282422211907,2,0x1000100000000000000000000⟩ :=
  fork (s:=⟨8,0x4841282422211907,2,0x1000100000000000000000000⟩) (includeChild 80 n05811 (includeChild 96 n05813 (noneLeft _))) (by decide +kernel)
theorem n05815 : Solved ⟨9,0x605041282422211907,1,0x0⟩ :=
  overfull 5 (by decide +kernel)
theorem n05814 : Solved ⟨8,0x5041282422211907,2,0x1000000000000000000000000⟩ :=
  fork (s:=⟨8,0x5041282422211907,2,0x1000000000000000000000000⟩) (includeChild 96 n05815 (noneLeft _)) (by decide +kernel)
theorem n05816 : Solved ⟨8,0x6041282422211907,2,0x0⟩ :=
  overfull 5 (by decide +kernel)
theorem n05797 : Solved ⟨7,0x41282422211907,3,0x1000101140000000000000000⟩ :=
  fork (s:=⟨7,0x41282422211907,3,0x1000101140000000000000000⟩) (includeChild 66 n05798 (includeChild 68 n05809 (includeChild 72 n05810 (includeChild 80 n05814 (includeChild 96 n05816 (noneLeft _)))))) (by decide +kernel)
theorem n05820 : Solved ⟨10,0x50484442282422211907,0,0x1000000000000000000000000⟩ :=
  identify 832 0xfecbda9473658210 0x4213056 (by decide +kernel)
theorem n05821 : Solved ⟨10,0x60484442282422211907,0,0x0⟩ :=
  overfull 5 (by decide +kernel)
theorem n05819 : Solved ⟨9,0x484442282422211907,1,0x1000100000000000000000000⟩ :=
  fork (s:=⟨9,0x484442282422211907,1,0x1000100000000000000000000⟩) (includeChild 80 n05820 (includeChild 96 n05821 (noneLeft _))) (by decide +kernel)
theorem n05823 : Solved ⟨10,0x60504442282422211907,0,0x0⟩ :=
  overfull 5 (by decide +kernel)
theorem n05822 : Solved ⟨9,0x504442282422211907,1,0x1000000000000000000000000⟩ :=
  fork (s:=⟨9,0x504442282422211907,1,0x1000000000000000000000000⟩) (includeChild 96 n05823 (noneLeft _)) (by decide +kernel)
theorem n05824 : Solved ⟨9,0x604442282422211907,1,0x0⟩ :=
  overfull 5 (by decide +kernel)
theorem n05818 : Solved ⟨8,0x4442282422211907,2,0x1000101000000000000000000⟩ :=
  fork (s:=⟨8,0x4442282422211907,2,0x1000101000000000000000000⟩) (includeChild 72 n05819 (includeChild 80 n05822 (includeChild 96 n05824 (noneLeft _)))) (by decide +kernel)
theorem n05827 : Solved ⟨10,0x60504842282422211907,0,0x0⟩ :=
  overfull 5 (by decide +kernel)
theorem n05826 : Solved ⟨9,0x504842282422211907,1,0x1000000000000000000000000⟩ :=
  fork (s:=⟨9,0x504842282422211907,1,0x1000000000000000000000000⟩) (includeChild 96 n05827 (noneLeft _)) (by decide +kernel)
theorem n05828 : Solved ⟨9,0x604842282422211907,1,0x0⟩ :=
  overfull 5 (by decide +kernel)
theorem n05825 : Solved ⟨8,0x4842282422211907,2,0x1000100000000000000000000⟩ :=
  fork (s:=⟨8,0x4842282422211907,2,0x1000100000000000000000000⟩) (includeChild 80 n05826 (includeChild 96 n05828 (noneLeft _))) (by decide +kernel)
theorem n05830 : Solved ⟨9,0x605042282422211907,1,0x0⟩ :=
  overfull 5 (by decide +kernel)
theorem n05829 : Solved ⟨8,0x5042282422211907,2,0x1000000000000000000000000⟩ :=
  fork (s:=⟨8,0x5042282422211907,2,0x1000000000000000000000000⟩) (includeChild 96 n05830 (noneLeft _)) (by decide +kernel)
theorem n05831 : Solved ⟨8,0x6042282422211907,2,0x0⟩ :=
  overfull 5 (by decide +kernel)
theorem n05817 : Solved ⟨7,0x42282422211907,3,0x1000101100000000000000000⟩ :=
  fork (s:=⟨7,0x42282422211907,3,0x1000101100000000000000000⟩) (includeChild 68 n05818 (includeChild 72 n05825 (includeChild 80 n05829 (includeChild 96 n05831 (noneLeft _))))) (by decide +kernel)
theorem n05832 : Solved ⟨7,0x44282422211907,3,0x1000101000000000000000000⟩ :=
  smaller 0x6534210 0x6543120 6 (by decide +kernel)
theorem n05835 : Solved ⟨9,0x605048282422211907,1,0x0⟩ :=
  overfull 5 (by decide +kernel)
theorem n05834 : Solved ⟨8,0x5048282422211907,2,0x1000000000000000000000000⟩ :=
  fork (s:=⟨8,0x5048282422211907,2,0x1000000000000000000000000⟩) (includeChild 96 n05835 (noneLeft _)) (by decide +kernel)
theorem n05836 : Solved ⟨8,0x6048282422211907,2,0x0⟩ :=
  overfull 5 (by decide +kernel)
theorem n05833 : Solved ⟨7,0x48282422211907,3,0x1000100000000000000000000⟩ :=
  fork (s:=⟨7,0x48282422211907,3,0x1000100000000000000000000⟩) (includeChild 80 n05834 (includeChild 96 n05836 (noneLeft _))) (by decide +kernel)
theorem n05838 : Solved ⟨8,0x6050282422211907,2,0x0⟩ :=
  overfull 5 (by decide +kernel)
theorem n05837 : Solved ⟨7,0x50282422211907,3,0x1000000000000000000000000⟩ :=
  fork (s:=⟨7,0x50282422211907,3,0x1000000000000000000000000⟩) (includeChild 96 n05838 (noneLeft _)) (by decide +kernel)
theorem n05839 : Solved ⟨7,0x60282422211907,3,0x0⟩ :=
  overfull 5 (by decide +kernel)
theorem n05795 : Solved ⟨6,0x282422211907,4,0x1000101160001000000000000⟩ :=
  fork (s:=⟨6,0x282422211907,4,0x1000101160001000000000000⟩) (includeChild 48 n05796 (includeChild 65 n05797 (includeChild 66 n05817 (includeChild 68 n05832 (includeChild 72 n05833 (includeChild 80 n05837 (includeChild 96 n05839 (noneLeft _)))))))) (by decide +kernel)
theorem n05840 : Solved ⟨6,0x302422211907,4,0x1000101160000000000000000⟩ :=
  smaller 0x543210 0x6534210 5 (by decide +kernel)
theorem n05844 : Solved ⟨9,0x484442412422211907,1,0x1000100000000000000000000⟩ :=
  smaller 0x432876510 0x5643210 5 (by decide +kernel)
theorem n05845 : Solved ⟨9,0x504442412422211907,1,0x1000000000000000000000000⟩ :=
  smaller 0x432876510 0x5643210 5 (by decide +kernel)
theorem n05846 : Solved ⟨9,0x604442412422211907,1,0x0⟩ :=
  fork (s:=⟨9,0x604442412422211907,1,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n05843 : Solved ⟨8,0x4442412422211907,2,0x1000101000000000000000000⟩ :=
  fork (s:=⟨8,0x4442412422211907,2,0x1000101000000000000000000⟩) (includeChild 72 n05844 (includeChild 80 n05845 (includeChild 96 n05846 (noneLeft _)))) (by decide +kernel)
theorem n05848 : Solved ⟨9,0x504842412422211907,1,0x1000000000000000000000000⟩ :=
  smaller 0x432687501 0x5621430 5 (by decide +kernel)
theorem n05849 : Solved ⟨9,0x604842412422211907,1,0x0⟩ :=
  fork (s:=⟨9,0x604842412422211907,1,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n05847 : Solved ⟨8,0x4842412422211907,2,0x1000100000000000000000000⟩ :=
  fork (s:=⟨8,0x4842412422211907,2,0x1000100000000000000000000⟩) (includeChild 80 n05848 (includeChild 96 n05849 (noneLeft _))) (by decide +kernel)
theorem n05850 : Solved ⟨8,0x5042412422211907,2,0x1000000000000000000000000⟩ :=
  smaller 0x76543210 0x6534210 7 (by decide +kernel)
theorem n05851 : Solved ⟨8,0x6042412422211907,2,0x0⟩ :=
  fork (s:=⟨8,0x6042412422211907,2,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n05842 : Solved ⟨7,0x42412422211907,3,0x1000101100000000000000000⟩ :=
  fork (s:=⟨7,0x42412422211907,3,0x1000101100000000000000000⟩) (includeChild 68 n05843 (includeChild 72 n05847 (includeChild 80 n05850 (includeChild 96 n05851 (noneLeft _))))) (by decide +kernel)
theorem n05852 : Solved ⟨7,0x44412422211907,3,0x1000101000000000000000000⟩ :=
  smaller 0x6534210 0x6543120 6 (by decide +kernel)
theorem n05855 : Solved ⟨9,0x605048412422211907,1,0x0⟩ :=
  fork (s:=⟨9,0x605048412422211907,1,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n05854 : Solved ⟨8,0x5048412422211907,2,0x1000000000000000000000000⟩ :=
  fork (s:=⟨8,0x5048412422211907,2,0x1000000000000000000000000⟩) (includeChild 96 n05855 (noneLeft _)) (by decide +kernel)
theorem n05856 : Solved ⟨8,0x6048412422211907,2,0x0⟩ :=
  fork (s:=⟨8,0x6048412422211907,2,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n05853 : Solved ⟨7,0x48412422211907,3,0x1000100000000000000000000⟩ :=
  fork (s:=⟨7,0x48412422211907,3,0x1000100000000000000000000⟩) (includeChild 80 n05854 (includeChild 96 n05856 (noneLeft _))) (by decide +kernel)
theorem n05857 : Solved ⟨7,0x50412422211907,3,0x1000000000000000000000000⟩ :=
  smaller 0x6543210 0x6534210 6 (by decide +kernel)
theorem n05858 : Solved ⟨7,0x60412422211907,3,0x0⟩ :=
  fork (s:=⟨7,0x60412422211907,3,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n05841 : Solved ⟨6,0x412422211907,4,0x1000101140000000000000000⟩ :=
  fork (s:=⟨6,0x412422211907,4,0x1000101140000000000000000⟩) (includeChild 66 n05842 (includeChild 68 n05852 (includeChild 72 n05853 (includeChild 80 n05857 (includeChild 96 n05858 (noneLeft _)))))) (by decide +kernel)
theorem n05863 : Solved ⟨10,0x60504844422422211907,0,0x0⟩ :=
  overfull 6 (by decide +kernel)
theorem n05862 : Solved ⟨9,0x504844422422211907,1,0x1000000000000000000000000⟩ :=
  fork (s:=⟨9,0x504844422422211907,1,0x1000000000000000000000000⟩) (includeChild 96 n05863 (noneLeft _)) (by decide +kernel)
theorem n05864 : Solved ⟨9,0x604844422422211907,1,0x0⟩ :=
  fork (s:=⟨9,0x604844422422211907,1,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n05861 : Solved ⟨8,0x4844422422211907,2,0x1000100000000000000000000⟩ :=
  fork (s:=⟨8,0x4844422422211907,2,0x1000100000000000000000000⟩) (includeChild 80 n05862 (includeChild 96 n05864 (noneLeft _))) (by decide +kernel)
theorem n05865 : Solved ⟨8,0x5044422422211907,2,0x1000000000000000000000000⟩ :=
  smaller 0x76543210 0x6534210 7 (by decide +kernel)
theorem n05866 : Solved ⟨8,0x6044422422211907,2,0x0⟩ :=
  fork (s:=⟨8,0x6044422422211907,2,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n05860 : Solved ⟨7,0x44422422211907,3,0x1000101000000000000000000⟩ :=
  fork (s:=⟨7,0x44422422211907,3,0x1000101000000000000000000⟩) (includeChild 72 n05861 (includeChild 80 n05865 (includeChild 96 n05866 (noneLeft _)))) (by decide +kernel)
theorem n05869 : Solved ⟨9,0x605048422422211907,1,0x0⟩ :=
  fork (s:=⟨9,0x605048422422211907,1,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n05868 : Solved ⟨8,0x5048422422211907,2,0x1000000000000000000000000⟩ :=
  fork (s:=⟨8,0x5048422422211907,2,0x1000000000000000000000000⟩) (includeChild 96 n05869 (noneLeft _)) (by decide +kernel)
theorem n05870 : Solved ⟨8,0x6048422422211907,2,0x0⟩ :=
  fork (s:=⟨8,0x6048422422211907,2,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n05867 : Solved ⟨7,0x48422422211907,3,0x1000100000000000000000000⟩ :=
  fork (s:=⟨7,0x48422422211907,3,0x1000100000000000000000000⟩) (includeChild 80 n05868 (includeChild 96 n05870 (noneLeft _))) (by decide +kernel)
theorem n05871 : Solved ⟨7,0x50422422211907,3,0x1000000000000000000000000⟩ :=
  smaller 0x6543210 0x6534210 6 (by decide +kernel)
theorem n05872 : Solved ⟨7,0x60422422211907,3,0x0⟩ :=
  fork (s:=⟨7,0x60422422211907,3,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n05859 : Solved ⟨6,0x422422211907,4,0x1000101100000000000000000⟩ :=
  fork (s:=⟨6,0x422422211907,4,0x1000101100000000000000000⟩) (includeChild 68 n05860 (includeChild 72 n05867 (includeChild 80 n05871 (includeChild 96 n05872 (noneLeft _))))) (by decide +kernel)
theorem n05873 : Solved ⟨6,0x442422211907,4,0x1000101000000000000000000⟩ :=
  smaller 0x534210 0x6543120 5 (by decide +kernel)
theorem n05876 : Solved ⟨8,0x6050482422211907,2,0x0⟩ :=
  fork (s:=⟨8,0x6050482422211907,2,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n05875 : Solved ⟨7,0x50482422211907,3,0x1000000000000000000000000⟩ :=
  fork (s:=⟨7,0x50482422211907,3,0x1000000000000000000000000⟩) (includeChild 96 n05876 (noneLeft _)) (by decide +kernel)
theorem n05877 : Solved ⟨7,0x60482422211907,3,0x0⟩ :=
  fork (s:=⟨7,0x60482422211907,3,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n05874 : Solved ⟨6,0x482422211907,4,0x1000100000000000000000000⟩ :=
  fork (s:=⟨6,0x482422211907,4,0x1000100000000000000000000⟩) (includeChild 80 n05875 (includeChild 96 n05877 (noneLeft _))) (by decide +kernel)
theorem n05878 : Solved ⟨6,0x502422211907,4,0x1000000000000000000000000⟩ :=
  smaller 0x543210 0x6534210 5 (by decide +kernel)
theorem n05879 : Solved ⟨6,0x602422211907,4,0x0⟩ :=
  fork (s:=⟨6,0x602422211907,4,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n05794 : Solved ⟨5,0x2422211907,5,0x1000101160001010000000000⟩ :=
  fork (s:=⟨5,0x2422211907,5,0x1000101160001010000000000⟩) (includeChild 40 n05795 (includeChild 48 n05840 (includeChild 65 n05841 (includeChild 66 n05859 (includeChild 68 n05873 (includeChild 72 n05874 (includeChild 80 n05878 (includeChild 96 n05879 (noneLeft _))))))))) (by decide +kernel)
theorem n05881 : Solved ⟨6,0x302822211907,4,0x1000101160000000000000000⟩ :=
  smaller 0x354201 0x6521430 4 (by decide +kernel)
theorem n05884 : Solved ⟨8,0x4442412822211907,2,0x1000101000000000000000000⟩ :=
  smaller 0x43276510 0x5643210 4 (by decide +kernel)
theorem n05886 : Solved ⟨9,0x504842412822211907,1,0x1000000000000000000000000⟩ :=
  smaller 0x432876510 0x5643210 5 (by decide +kernel)
theorem n05887 : Solved ⟨9,0x604842412822211907,1,0x0⟩ :=
  fork (s:=⟨9,0x604842412822211907,1,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n05885 : Solved ⟨8,0x4842412822211907,2,0x1000100000000000000000000⟩ :=
  fork (s:=⟨8,0x4842412822211907,2,0x1000100000000000000000000⟩) (includeChild 80 n05886 (includeChild 96 n05887 (noneLeft _))) (by decide +kernel)
theorem n05889 : Solved ⟨9,0x605042412822211907,1,0x0⟩ :=
  fork (s:=⟨9,0x605042412822211907,1,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n05888 : Solved ⟨8,0x5042412822211907,2,0x1000000000000000000000000⟩ :=
  fork (s:=⟨8,0x5042412822211907,2,0x1000000000000000000000000⟩) (includeChild 96 n05889 (noneLeft _)) (by decide +kernel)
theorem n05890 : Solved ⟨8,0x6042412822211907,2,0x0⟩ :=
  fork (s:=⟨8,0x6042412822211907,2,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n05883 : Solved ⟨7,0x42412822211907,3,0x1000101100000000000000000⟩ :=
  fork (s:=⟨7,0x42412822211907,3,0x1000101100000000000000000⟩) (includeChild 68 n05884 (includeChild 72 n05885 (includeChild 80 n05888 (includeChild 96 n05890 (noneLeft _))))) (by decide +kernel)
theorem n05892 : Solved ⟨8,0x4844412822211907,2,0x1000100000000000000000000⟩ :=
  smaller 0x67534201 0x6521430 6 (by decide +kernel)
theorem n05894 : Solved ⟨9,0x605044412822211907,1,0x0⟩ :=
  fork (s:=⟨9,0x605044412822211907,1,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n05893 : Solved ⟨8,0x5044412822211907,2,0x1000000000000000000000000⟩ :=
  fork (s:=⟨8,0x5044412822211907,2,0x1000000000000000000000000⟩) (includeChild 96 n05894 (noneLeft _)) (by decide +kernel)
theorem n05895 : Solved ⟨8,0x6044412822211907,2,0x0⟩ :=
  fork (s:=⟨8,0x6044412822211907,2,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n05891 : Solved ⟨7,0x44412822211907,3,0x1000101000000000000000000⟩ :=
  fork (s:=⟨7,0x44412822211907,3,0x1000101000000000000000000⟩) (includeChild 72 n05892 (includeChild 80 n05893 (includeChild 96 n05895 (noneLeft _)))) (by decide +kernel)
theorem n05896 : Solved ⟨7,0x48412822211907,3,0x1000100000000000000000000⟩ :=
  smaller 0x6534201 0x6521430 6 (by decide +kernel)
theorem n05897 : Solved ⟨7,0x50412822211907,3,0x1000000000000000000000000⟩ :=
  smaller 0x6534201 0x6521430 6 (by decide +kernel)
theorem n05898 : Solved ⟨7,0x60412822211907,3,0x0⟩ :=
  fork (s:=⟨7,0x60412822211907,3,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n05882 : Solved ⟨6,0x412822211907,4,0x1000101140000000000000000⟩ :=
  fork (s:=⟨6,0x412822211907,4,0x1000101140000000000000000⟩) (includeChild 66 n05883 (includeChild 68 n05891 (includeChild 72 n05896 (includeChild 80 n05897 (includeChild 96 n05898 (noneLeft _)))))) (by decide +kernel)
theorem n05903 : Solved ⟨10,0x60504844422822211907,0,0x0⟩ :=
  overfull 6 (by decide +kernel)
theorem n05902 : Solved ⟨9,0x504844422822211907,1,0x1000000000000000000000000⟩ :=
  fork (s:=⟨9,0x504844422822211907,1,0x1000000000000000000000000⟩) (includeChild 96 n05903 (noneLeft _)) (by decide +kernel)
theorem n05904 : Solved ⟨9,0x604844422822211907,1,0x0⟩ :=
  fork (s:=⟨9,0x604844422822211907,1,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n05901 : Solved ⟨8,0x4844422822211907,2,0x1000100000000000000000000⟩ :=
  fork (s:=⟨8,0x4844422822211907,2,0x1000100000000000000000000⟩) (includeChild 80 n05902 (includeChild 96 n05904 (noneLeft _))) (by decide +kernel)
theorem n05906 : Solved ⟨9,0x605044422822211907,1,0x0⟩ :=
  fork (s:=⟨9,0x605044422822211907,1,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n05905 : Solved ⟨8,0x5044422822211907,2,0x1000000000000000000000000⟩ :=
  fork (s:=⟨8,0x5044422822211907,2,0x1000000000000000000000000⟩) (includeChild 96 n05906 (noneLeft _)) (by decide +kernel)
theorem n05907 : Solved ⟨8,0x6044422822211907,2,0x0⟩ :=
  fork (s:=⟨8,0x6044422822211907,2,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n05900 : Solved ⟨7,0x44422822211907,3,0x1000101000000000000000000⟩ :=
  fork (s:=⟨7,0x44422822211907,3,0x1000101000000000000000000⟩) (includeChild 72 n05901 (includeChild 80 n05905 (includeChild 96 n05907 (noneLeft _)))) (by decide +kernel)
theorem n05909 : Solved ⟨8,0x5048422822211907,2,0x1000000000000000000000000⟩ :=
  smaller 0x57634201 0x6521430 6 (by decide +kernel)
theorem n05910 : Solved ⟨8,0x6048422822211907,2,0x0⟩ :=
  fork (s:=⟨8,0x6048422822211907,2,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n05908 : Solved ⟨7,0x48422822211907,3,0x1000100000000000000000000⟩ :=
  fork (s:=⟨7,0x48422822211907,3,0x1000100000000000000000000⟩) (includeChild 80 n05909 (includeChild 96 n05910 (noneLeft _))) (by decide +kernel)
theorem n05912 : Solved ⟨8,0x6050422822211907,2,0x0⟩ :=
  fork (s:=⟨8,0x6050422822211907,2,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n05911 : Solved ⟨7,0x50422822211907,3,0x1000000000000000000000000⟩ :=
  fork (s:=⟨7,0x50422822211907,3,0x1000000000000000000000000⟩) (includeChild 96 n05912 (noneLeft _)) (by decide +kernel)
theorem n05913 : Solved ⟨7,0x60422822211907,3,0x0⟩ :=
  fork (s:=⟨7,0x60422822211907,3,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n05899 : Solved ⟨6,0x422822211907,4,0x1000101100000000000000000⟩ :=
  fork (s:=⟨6,0x422822211907,4,0x1000101100000000000000000⟩) (includeChild 68 n05900 (includeChild 72 n05908 (includeChild 80 n05911 (includeChild 96 n05913 (noneLeft _))))) (by decide +kernel)
theorem n05915 : Solved ⟨7,0x48442822211907,3,0x1000100000000000000000000⟩ :=
  smaller 0x5634201 0x6521430 5 (by decide +kernel)
theorem n05917 : Solved ⟨8,0x6050442822211907,2,0x0⟩ :=
  fork (s:=⟨8,0x6050442822211907,2,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n05916 : Solved ⟨7,0x50442822211907,3,0x1000000000000000000000000⟩ :=
  fork (s:=⟨7,0x50442822211907,3,0x1000000000000000000000000⟩) (includeChild 96 n05917 (noneLeft _)) (by decide +kernel)
theorem n05918 : Solved ⟨7,0x60442822211907,3,0x0⟩ :=
  fork (s:=⟨7,0x60442822211907,3,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n05914 : Solved ⟨6,0x442822211907,4,0x1000101000000000000000000⟩ :=
  fork (s:=⟨6,0x442822211907,4,0x1000101000000000000000000⟩) (includeChild 72 n05915 (includeChild 80 n05916 (includeChild 96 n05918 (noneLeft _)))) (by decide +kernel)
theorem n05919 : Solved ⟨6,0x482822211907,4,0x1000100000000000000000000⟩ :=
  smaller 0x534201 0x6521430 5 (by decide +kernel)
theorem n05920 : Solved ⟨6,0x502822211907,4,0x1000000000000000000000000⟩ :=
  smaller 0x534201 0x6521430 5 (by decide +kernel)
theorem n05921 : Solved ⟨6,0x602822211907,4,0x0⟩ :=
  fork (s:=⟨6,0x602822211907,4,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n05880 : Solved ⟨5,0x2822211907,5,0x1000101160001000000000000⟩ :=
  fork (s:=⟨5,0x2822211907,5,0x1000101160001000000000000⟩) (includeChild 48 n05881 (includeChild 65 n05882 (includeChild 66 n05899 (includeChild 68 n05914 (includeChild 72 n05919 (includeChild 80 n05920 (includeChild 96 n05921 (noneLeft _)))))))) (by decide +kernel)
theorem n05922 : Solved ⟨5,0x3022211907,5,0x1000101160000000000000000⟩ :=
  smaller 0x43210 0x6534210 4 (by decide +kernel)
theorem n05925 : Solved ⟨7,0x44424122211907,3,0x1000101000000000000000000⟩ :=
  smaller 0x3265410 0x5643210 4 (by decide +kernel)
theorem n05926 : Solved ⟨7,0x48424122211907,3,0x1000100000000000000000000⟩ :=
  smaller 0x3265410 0x5643210 4 (by decide +kernel)
theorem n05927 : Solved ⟨7,0x50424122211907,3,0x1000000000000000000000000⟩ :=
  smaller 0x3265410 0x5643210 4 (by decide +kernel)
theorem n05928 : Solved ⟨7,0x60424122211907,3,0x0⟩ :=
  fork (s:=⟨7,0x60424122211907,3,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n05924 : Solved ⟨6,0x424122211907,4,0x1000101100000000000000000⟩ :=
  fork (s:=⟨6,0x424122211907,4,0x1000101100000000000000000⟩) (includeChild 68 n05925 (includeChild 72 n05926 (includeChild 80 n05927 (includeChild 96 n05928 (noneLeft _))))) (by decide +kernel)
theorem n05930 : Solved ⟨7,0x48444122211907,3,0x1000100000000000000000000⟩ :=
  smaller 0x3265410 0x5643120 4 (by decide +kernel)
theorem n05931 : Solved ⟨7,0x50444122211907,3,0x1000000000000000000000000⟩ :=
  smaller 0x6543210 0x6534210 6 (by decide +kernel)
theorem n05932 : Solved ⟨7,0x60444122211907,3,0x0⟩ :=
  fork (s:=⟨7,0x60444122211907,3,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n05929 : Solved ⟨6,0x444122211907,4,0x1000101000000000000000000⟩ :=
  fork (s:=⟨6,0x444122211907,4,0x1000101000000000000000000⟩) (includeChild 72 n05930 (includeChild 80 n05931 (includeChild 96 n05932 (noneLeft _)))) (by decide +kernel)
theorem n05934 : Solved ⟨7,0x50484122211907,3,0x1000000000000000000000000⟩ :=
  smaller 0x3265401 0x5621430 4 (by decide +kernel)
theorem n05935 : Solved ⟨7,0x60484122211907,3,0x0⟩ :=
  fork (s:=⟨7,0x60484122211907,3,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n05933 : Solved ⟨6,0x484122211907,4,0x1000100000000000000000000⟩ :=
  fork (s:=⟨6,0x484122211907,4,0x1000100000000000000000000⟩) (includeChild 80 n05934 (includeChild 96 n05935 (noneLeft _))) (by decide +kernel)
theorem n05936 : Solved ⟨6,0x504122211907,4,0x1000000000000000000000000⟩ :=
  smaller 0x543210 0x6534210 5 (by decide +kernel)
theorem n05937 : Solved ⟨6,0x604122211907,4,0x0⟩ :=
  fork (s:=⟨6,0x604122211907,4,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n05923 : Solved ⟨5,0x4122211907,5,0x1000101140000000000000000⟩ :=
  fork (s:=⟨5,0x4122211907,5,0x1000101140000000000000000⟩) (includeChild 66 n05924 (includeChild 68 n05929 (includeChild 72 n05933 (includeChild 80 n05936 (includeChild 96 n05937 (noneLeft _)))))) (by decide +kernel)
theorem n05942 : Solved ⟨9,0x605048444222211907,1,0x0⟩ :=
  overfull 6 (by decide +kernel)
theorem n05941 : Solved ⟨8,0x5048444222211907,2,0x1000000000000000000000000⟩ :=
  fork (s:=⟨8,0x5048444222211907,2,0x1000000000000000000000000⟩) (includeChild 96 n05942 (noneLeft _)) (by decide +kernel)
theorem n05943 : Solved ⟨8,0x6048444222211907,2,0x0⟩ :=
  fork (s:=⟨8,0x6048444222211907,2,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n05940 : Solved ⟨7,0x48444222211907,3,0x1000100000000000000000000⟩ :=
  fork (s:=⟨7,0x48444222211907,3,0x1000100000000000000000000⟩) (includeChild 80 n05941 (includeChild 96 n05943 (noneLeft _))) (by decide +kernel)
theorem n05944 : Solved ⟨7,0x50444222211907,3,0x1000000000000000000000000⟩ :=
  smaller 0x6543210 0x6534210 6 (by decide +kernel)
theorem n05945 : Solved ⟨7,0x60444222211907,3,0x0⟩ :=
  fork (s:=⟨7,0x60444222211907,3,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n05939 : Solved ⟨6,0x444222211907,4,0x1000101000000000000000000⟩ :=
  fork (s:=⟨6,0x444222211907,4,0x1000101000000000000000000⟩) (includeChild 72 n05940 (includeChild 80 n05944 (includeChild 96 n05945 (noneLeft _)))) (by decide +kernel)
theorem n05948 : Solved ⟨8,0x6050484222211907,2,0x0⟩ :=
  fork (s:=⟨8,0x6050484222211907,2,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n05947 : Solved ⟨7,0x50484222211907,3,0x1000000000000000000000000⟩ :=
  fork (s:=⟨7,0x50484222211907,3,0x1000000000000000000000000⟩) (includeChild 96 n05948 (noneLeft _)) (by decide +kernel)
theorem n05949 : Solved ⟨7,0x60484222211907,3,0x0⟩ :=
  fork (s:=⟨7,0x60484222211907,3,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n05946 : Solved ⟨6,0x484222211907,4,0x1000100000000000000000000⟩ :=
  fork (s:=⟨6,0x484222211907,4,0x1000100000000000000000000⟩) (includeChild 80 n05947 (includeChild 96 n05949 (noneLeft _))) (by decide +kernel)
theorem n05950 : Solved ⟨6,0x504222211907,4,0x1000000000000000000000000⟩ :=
  smaller 0x543210 0x6534210 5 (by decide +kernel)
theorem n05951 : Solved ⟨6,0x604222211907,4,0x0⟩ :=
  fork (s:=⟨6,0x604222211907,4,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n05938 : Solved ⟨5,0x4222211907,5,0x1000101100000000000000000⟩ :=
  fork (s:=⟨5,0x4222211907,5,0x1000101100000000000000000⟩) (includeChild 68 n05939 (includeChild 72 n05946 (includeChild 80 n05950 (includeChild 96 n05951 (noneLeft _))))) (by decide +kernel)
theorem n05955 : Solved ⟨8,0x6050484422211907,2,0x0⟩ :=
  fork (s:=⟨8,0x6050484422211907,2,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n05954 : Solved ⟨7,0x50484422211907,3,0x1000000000000000000000000⟩ :=
  fork (s:=⟨7,0x50484422211907,3,0x1000000000000000000000000⟩) (includeChild 96 n05955 (noneLeft _)) (by decide +kernel)
theorem n05956 : Solved ⟨7,0x60484422211907,3,0x0⟩ :=
  fork (s:=⟨7,0x60484422211907,3,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n05953 : Solved ⟨6,0x484422211907,4,0x1000100000000000000000000⟩ :=
  fork (s:=⟨6,0x484422211907,4,0x1000100000000000000000000⟩) (includeChild 80 n05954 (includeChild 96 n05956 (noneLeft _))) (by decide +kernel)
theorem n05957 : Solved ⟨6,0x504422211907,4,0x1000000000000000000000000⟩ :=
  smaller 0x543210 0x6534210 5 (by decide +kernel)
theorem n05958 : Solved ⟨6,0x604422211907,4,0x0⟩ :=
  fork (s:=⟨6,0x604422211907,4,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n05952 : Solved ⟨5,0x4422211907,5,0x1000101000000000000000000⟩ :=
  fork (s:=⟨5,0x4422211907,5,0x1000101000000000000000000⟩) (includeChild 72 n05953 (includeChild 80 n05957 (includeChild 96 n05958 (noneLeft _)))) (by decide +kernel)
theorem n05961 : Solved ⟨7,0x60504822211907,3,0x0⟩ :=
  fork (s:=⟨7,0x60504822211907,3,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n05960 : Solved ⟨6,0x504822211907,4,0x1000000000000000000000000⟩ :=
  fork (s:=⟨6,0x504822211907,4,0x1000000000000000000000000⟩) (includeChild 96 n05961 (noneLeft _)) (by decide +kernel)
theorem n05962 : Solved ⟨6,0x604822211907,4,0x0⟩ :=
  fork (s:=⟨6,0x604822211907,4,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n05959 : Solved ⟨5,0x4822211907,5,0x1000100000000000000000000⟩ :=
  fork (s:=⟨5,0x4822211907,5,0x1000100000000000000000000⟩) (includeChild 80 n05960 (includeChild 96 n05962 (noneLeft _))) (by decide +kernel)
theorem n05963 : Solved ⟨5,0x5022211907,5,0x1000000000000000000000000⟩ :=
  smaller 0x43210 0x6534210 4 (by decide +kernel)
theorem n05964 : Solved ⟨5,0x6022211907,5,0x0⟩ :=
  fork (s:=⟨5,0x6022211907,5,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n05793 : Solved ⟨4,0x22211907,6,0x1000101160001011000000000⟩ :=
  fork (s:=⟨4,0x22211907,6,0x1000101160001011000000000⟩) (includeChild 36 n05794 (includeChild 40 n05880 (includeChild 48 n05922 (includeChild 65 n05923 (includeChild 66 n05938 (includeChild 68 n05952 (includeChild 72 n05959 (includeChild 80 n05963 (includeChild 96 n05964 (noneLeft _)))))))))) (by decide +kernel)
theorem n05965 : Solved ⟨4,0x24211907,6,0x1000101160001010000000000⟩ :=
  smaller 0x3210 0x6543120 3 (by decide +kernel)
theorem n05966 : Solved ⟨4,0x28211907,6,0x1000101160001000000000000⟩ :=
  smaller 0x3201 0x6521430 3 (by decide +kernel)
theorem n05967 : Solved ⟨4,0x30211907,6,0x1000101160000000000000000⟩ :=
  smaller 0x3210 0x6534210 3 (by decide +kernel)
theorem n05969 : Solved ⟨5,0x4241211907,5,0x1000101100000000000000000⟩ :=
  smaller 0x24310 0x5643210 3 (by decide +kernel)
theorem n05970 : Solved ⟨5,0x4441211907,5,0x1000101000000000000000000⟩ :=
  smaller 0x24310 0x5643210 3 (by decide +kernel)
theorem n05971 : Solved ⟨5,0x4841211907,5,0x1000100000000000000000000⟩ :=
  smaller 0x24310 0x5643210 3 (by decide +kernel)
theorem n05972 : Solved ⟨5,0x5041211907,5,0x1000000000000000000000000⟩ :=
  smaller 0x24310 0x5643210 3 (by decide +kernel)
theorem n05973 : Solved ⟨5,0x6041211907,5,0x0⟩ :=
  fork (s:=⟨5,0x6041211907,5,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n05968 : Solved ⟨4,0x41211907,6,0x1000101140000000000000000⟩ :=
  fork (s:=⟨4,0x41211907,6,0x1000101140000000000000000⟩) (includeChild 66 n05969 (includeChild 68 n05970 (includeChild 72 n05971 (includeChild 80 n05972 (includeChild 96 n05973 (noneLeft _)))))) (by decide +kernel)
theorem n05978 : Solved ⟨8,0x6050484442211907,2,0x0⟩ :=
  overfull 6 (by decide +kernel)
theorem n05977 : Solved ⟨7,0x50484442211907,3,0x1000000000000000000000000⟩ :=
  fork (s:=⟨7,0x50484442211907,3,0x1000000000000000000000000⟩) (includeChild 96 n05978 (noneLeft _)) (by decide +kernel)
theorem n05979 : Solved ⟨7,0x60484442211907,3,0x0⟩ :=
  fork (s:=⟨7,0x60484442211907,3,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n05976 : Solved ⟨6,0x484442211907,4,0x1000100000000000000000000⟩ :=
  fork (s:=⟨6,0x484442211907,4,0x1000100000000000000000000⟩) (includeChild 80 n05977 (includeChild 96 n05979 (noneLeft _))) (by decide +kernel)
theorem n05980 : Solved ⟨6,0x504442211907,4,0x1000000000000000000000000⟩ :=
  smaller 0x543210 0x6534210 5 (by decide +kernel)
theorem n05981 : Solved ⟨6,0x604442211907,4,0x0⟩ :=
  fork (s:=⟨6,0x604442211907,4,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n05975 : Solved ⟨5,0x4442211907,5,0x1000101000000000000000000⟩ :=
  fork (s:=⟨5,0x4442211907,5,0x1000101000000000000000000⟩) (includeChild 72 n05976 (includeChild 80 n05980 (includeChild 96 n05981 (noneLeft _)))) (by decide +kernel)
theorem n05983 : Solved ⟨6,0x504842211907,4,0x1000000000000000000000000⟩ :=
  smaller 0x354201 0x6521430 4 (by decide +kernel)
theorem n05984 : Solved ⟨6,0x604842211907,4,0x0⟩ :=
  fork (s:=⟨6,0x604842211907,4,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n05982 : Solved ⟨5,0x4842211907,5,0x1000100000000000000000000⟩ :=
  fork (s:=⟨5,0x4842211907,5,0x1000100000000000000000000⟩) (includeChild 80 n05983 (includeChild 96 n05984 (noneLeft _))) (by decide +kernel)
theorem n05985 : Solved ⟨5,0x5042211907,5,0x1000000000000000000000000⟩ :=
  smaller 0x43210 0x6534210 4 (by decide +kernel)
theorem n05986 : Solved ⟨5,0x6042211907,5,0x0⟩ :=
  fork (s:=⟨5,0x6042211907,5,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n05974 : Solved ⟨4,0x42211907,6,0x1000101100000000000000000⟩ :=
  fork (s:=⟨4,0x42211907,6,0x1000101100000000000000000⟩) (includeChild 68 n05975 (includeChild 72 n05982 (includeChild 80 n05985 (includeChild 96 n05986 (noneLeft _))))) (by decide +kernel)
theorem n05987 : Solved ⟨4,0x44211907,6,0x1000101000000000000000000⟩ :=
  smaller 0x3210 0x6543120 3 (by decide +kernel)
theorem n05988 : Solved ⟨4,0x48211907,6,0x1000100000000000000000000⟩ :=
  smaller 0x3201 0x6521430 3 (by decide +kernel)
theorem n05989 : Solved ⟨4,0x50211907,6,0x1000000000000000000000000⟩ :=
  smaller 0x3210 0x6534210 3 (by decide +kernel)
theorem n05990 : Solved ⟨4,0x60211907,6,0x0⟩ :=
  fork (s:=⟨4,0x60211907,6,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n05792 : Solved ⟨3,0x211907,7,0x1000101160001011400000000⟩ :=
  fork (s:=⟨3,0x211907,7,0x1000101160001011400000000⟩) (includeChild 34 n05793 (includeChild 36 n05965 (includeChild 40 n05966 (includeChild 48 n05967 (includeChild 65 n05968 (includeChild 66 n05974 (includeChild 68 n05987 (includeChild 72 n05988 (includeChild 80 n05989 (includeChild 96 n05990 (noneLeft _))))))))))) (by decide +kernel)
end Prism.Frontier
end

section
set_option genInjectivity false
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 16384
namespace Prism.Frontier
theorem n05995 : Solved ⟨7,0x41302824221907,3,0x1000101140000000000000000⟩ :=
  smaller 0x5432610 0x5643210 2 (by decide +kernel)
theorem n05999 : Solved ⟨10,0x50484442302824221907,0,0x1000000000000000000000000⟩ :=
  identify 1078 0xbadfec3759482601 0x243156 (by decide +kernel)
theorem n06000 : Solved ⟨10,0x60484442302824221907,0,0x0⟩ :=
  overfull 5 (by decide +kernel)
theorem n05998 : Solved ⟨9,0x484442302824221907,1,0x1000100000000000000000000⟩ :=
  fork (s:=⟨9,0x484442302824221907,1,0x1000100000000000000000000⟩) (includeChild 80 n05999 (includeChild 96 n06000 (noneLeft _))) (by decide +kernel)
theorem n06001 : Solved ⟨9,0x504442302824221907,1,0x1000000000000000000000000⟩ :=
  smaller 0x876453210 0x6534210 8 (by decide +kernel)
theorem n06002 : Solved ⟨9,0x604442302824221907,1,0x0⟩ :=
  overfull 5 (by decide +kernel)
theorem n05997 : Solved ⟨8,0x4442302824221907,2,0x1000101000000000000000000⟩ :=
  fork (s:=⟨8,0x4442302824221907,2,0x1000101000000000000000000⟩) (includeChild 72 n05998 (includeChild 80 n06001 (includeChild 96 n06002 (noneLeft _)))) (by decide +kernel)
theorem n06004 : Solved ⟨9,0x504842302824221907,1,0x1000000000000000000000000⟩ :=
  smaller 0x687325401 0x6521430 7 (by decide +kernel)
theorem n06005 : Solved ⟨9,0x604842302824221907,1,0x0⟩ :=
  overfull 5 (by decide +kernel)
theorem n06003 : Solved ⟨8,0x4842302824221907,2,0x1000100000000000000000000⟩ :=
  fork (s:=⟨8,0x4842302824221907,2,0x1000100000000000000000000⟩) (includeChild 80 n06004 (includeChild 96 n06005 (noneLeft _))) (by decide +kernel)
theorem n06006 : Solved ⟨8,0x5042302824221907,2,0x1000000000000000000000000⟩ :=
  smaller 0x76453210 0x6534210 7 (by decide +kernel)
theorem n06007 : Solved ⟨8,0x6042302824221907,2,0x0⟩ :=
  overfull 5 (by decide +kernel)
theorem n05996 : Solved ⟨7,0x42302824221907,3,0x1000101100000000000000000⟩ :=
  fork (s:=⟨7,0x42302824221907,3,0x1000101100000000000000000⟩) (includeChild 68 n05997 (includeChild 72 n06003 (includeChild 80 n06006 (includeChild 96 n06007 (noneLeft _))))) (by decide +kernel)
theorem n06008 : Solved ⟨7,0x44302824221907,3,0x1000101000000000000000000⟩ :=
  smaller 0x6542310 0x6543120 6 (by decide +kernel)
theorem n06009 : Solved ⟨7,0x48302824221907,3,0x1000100000000000000000000⟩ :=
  smaller 0x6325401 0x6521430 6 (by decide +kernel)
theorem n06010 : Solved ⟨7,0x50302824221907,3,0x1000000000000000000000000⟩ :=
  smaller 0x6453210 0x6534210 6 (by decide +kernel)
theorem n06011 : Solved ⟨7,0x60302824221907,3,0x0⟩ :=
  overfull 5 (by decide +kernel)
theorem n05994 : Solved ⟨6,0x302824221907,4,0x1000101160000000000000000⟩ :=
  fork (s:=⟨6,0x302824221907,4,0x1000101160000000000000000⟩) (includeChild 65 n05995 (includeChild 66 n05996 (includeChild 68 n06008 (includeChild 72 n06009 (includeChild 80 n06010 (includeChild 96 n06011 (noneLeft _))))))) (by decide +kernel)
theorem n06012 : Solved ⟨6,0x412824221907,4,0x1000101140000000000000000⟩ :=
  smaller 0x432510 0x5643210 2 (by decide +kernel)
theorem n06016 : Solved ⟨9,0x504844422824221907,1,0x1000000000000000000000000⟩ :=
  smaller 0x432876510 0x5643210 5 (by decide +kernel)
theorem n06017 : Solved ⟨9,0x604844422824221907,1,0x0⟩ :=
  fork (s:=⟨9,0x604844422824221907,1,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n06015 : Solved ⟨8,0x4844422824221907,2,0x1000100000000000000000000⟩ :=
  fork (s:=⟨8,0x4844422824221907,2,0x1000100000000000000000000⟩) (includeChild 80 n06016 (includeChild 96 n06017 (noneLeft _))) (by decide +kernel)
theorem n06019 : Solved ⟨9,0x605044422824221907,1,0x0⟩ :=
  fork (s:=⟨9,0x605044422824221907,1,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n06018 : Solved ⟨8,0x5044422824221907,2,0x1000000000000000000000000⟩ :=
  fork (s:=⟨8,0x5044422824221907,2,0x1000000000000000000000000⟩) (includeChild 96 n06019 (noneLeft _)) (by decide +kernel)
theorem n06020 : Solved ⟨8,0x6044422824221907,2,0x0⟩ :=
  fork (s:=⟨8,0x6044422824221907,2,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n06014 : Solved ⟨7,0x44422824221907,3,0x1000101000000000000000000⟩ :=
  fork (s:=⟨7,0x44422824221907,3,0x1000101000000000000000000⟩) (includeChild 72 n06015 (includeChild 80 n06018 (includeChild 96 n06020 (noneLeft _)))) (by decide +kernel)
theorem n06023 : Solved ⟨9,0x605048422824221907,1,0x0⟩ :=
  fork (s:=⟨9,0x605048422824221907,1,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n06022 : Solved ⟨8,0x5048422824221907,2,0x1000000000000000000000000⟩ :=
  fork (s:=⟨8,0x5048422824221907,2,0x1000000000000000000000000⟩) (includeChild 96 n06023 (noneLeft _)) (by decide +kernel)
theorem n06024 : Solved ⟨8,0x6048422824221907,2,0x0⟩ :=
  fork (s:=⟨8,0x6048422824221907,2,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n06021 : Solved ⟨7,0x48422824221907,3,0x1000100000000000000000000⟩ :=
  fork (s:=⟨7,0x48422824221907,3,0x1000100000000000000000000⟩) (includeChild 80 n06022 (includeChild 96 n06024 (noneLeft _))) (by decide +kernel)
theorem n06026 : Solved ⟨8,0x6050422824221907,2,0x0⟩ :=
  fork (s:=⟨8,0x6050422824221907,2,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n06025 : Solved ⟨7,0x50422824221907,3,0x1000000000000000000000000⟩ :=
  fork (s:=⟨7,0x50422824221907,3,0x1000000000000000000000000⟩) (includeChild 96 n06026 (noneLeft _)) (by decide +kernel)
theorem n06027 : Solved ⟨7,0x60422824221907,3,0x0⟩ :=
  fork (s:=⟨7,0x60422824221907,3,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n06013 : Solved ⟨6,0x422824221907,4,0x1000101100000000000000000⟩ :=
  fork (s:=⟨6,0x422824221907,4,0x1000101100000000000000000⟩) (includeChild 68 n06014 (includeChild 72 n06021 (includeChild 80 n06025 (includeChild 96 n06027 (noneLeft _))))) (by decide +kernel)
theorem n06028 : Solved ⟨6,0x442824221907,4,0x1000101000000000000000000⟩ :=
  smaller 0x542310 0x6543120 5 (by decide +kernel)
theorem n06031 : Solved ⟨8,0x6050482824221907,2,0x0⟩ :=
  fork (s:=⟨8,0x6050482824221907,2,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n06030 : Solved ⟨7,0x50482824221907,3,0x1000000000000000000000000⟩ :=
  fork (s:=⟨7,0x50482824221907,3,0x1000000000000000000000000⟩) (includeChild 96 n06031 (noneLeft _)) (by decide +kernel)
theorem n06032 : Solved ⟨7,0x60482824221907,3,0x0⟩ :=
  fork (s:=⟨7,0x60482824221907,3,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n06029 : Solved ⟨6,0x482824221907,4,0x1000100000000000000000000⟩ :=
  fork (s:=⟨6,0x482824221907,4,0x1000100000000000000000000⟩) (includeChild 80 n06030 (includeChild 96 n06032 (noneLeft _))) (by decide +kernel)
theorem n06034 : Solved ⟨7,0x60502824221907,3,0x0⟩ :=
  fork (s:=⟨7,0x60502824221907,3,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n06033 : Solved ⟨6,0x502824221907,4,0x1000000000000000000000000⟩ :=
  fork (s:=⟨6,0x502824221907,4,0x1000000000000000000000000⟩) (includeChild 96 n06034 (noneLeft _)) (by decide +kernel)
theorem n06035 : Solved ⟨6,0x602824221907,4,0x0⟩ :=
  fork (s:=⟨6,0x602824221907,4,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n05993 : Solved ⟨5,0x2824221907,5,0x1000101160001000000000000⟩ :=
  fork (s:=⟨5,0x2824221907,5,0x1000101160001000000000000⟩) (includeChild 48 n05994 (includeChild 65 n06012 (includeChild 66 n06013 (includeChild 68 n06028 (includeChild 72 n06029 (includeChild 80 n06033 (includeChild 96 n06035 (noneLeft _)))))))) (by decide +kernel)
theorem n06036 : Solved ⟨5,0x3024221907,5,0x1000101160000000000000000⟩ :=
  smaller 0x43210 0x6534210 4 (by decide +kernel)
theorem n06037 : Solved ⟨5,0x4124221907,5,0x1000101140000000000000000⟩ :=
  smaller 0x32410 0x5643210 2 (by decide +kernel)
theorem n06040 : Solved ⟨7,0x48444224221907,3,0x1000100000000000000000000⟩ :=
  smaller 0x3265410 0x5643210 4 (by decide +kernel)
theorem n06041 : Solved ⟨7,0x50444224221907,3,0x1000000000000000000000000⟩ :=
  smaller 0x3265410 0x5643210 4 (by decide +kernel)
theorem n06042 : Solved ⟨7,0x60444224221907,3,0x0⟩ :=
  fork (s:=⟨7,0x60444224221907,3,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n06039 : Solved ⟨6,0x444224221907,4,0x1000101000000000000000000⟩ :=
  fork (s:=⟨6,0x444224221907,4,0x1000101000000000000000000⟩) (includeChild 72 n06040 (includeChild 80 n06041 (includeChild 96 n06042 (noneLeft _)))) (by decide +kernel)
theorem n06044 : Solved ⟨7,0x50484224221907,3,0x1000000000000000000000000⟩ :=
  smaller 0x3246501 0x5621430 4 (by decide +kernel)
theorem n06045 : Solved ⟨7,0x60484224221907,3,0x0⟩ :=
  fork (s:=⟨7,0x60484224221907,3,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n06043 : Solved ⟨6,0x484224221907,4,0x1000100000000000000000000⟩ :=
  fork (s:=⟨6,0x484224221907,4,0x1000100000000000000000000⟩) (includeChild 80 n06044 (includeChild 96 n06045 (noneLeft _))) (by decide +kernel)
theorem n06046 : Solved ⟨6,0x504224221907,4,0x1000000000000000000000000⟩ :=
  smaller 0x543210 0x6534210 5 (by decide +kernel)
theorem n06047 : Solved ⟨6,0x604224221907,4,0x0⟩ :=
  fork (s:=⟨6,0x604224221907,4,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n06038 : Solved ⟨5,0x4224221907,5,0x1000101100000000000000000⟩ :=
  fork (s:=⟨5,0x4224221907,5,0x1000101100000000000000000⟩) (includeChild 68 n06039 (includeChild 72 n06043 (includeChild 80 n06046 (includeChild 96 n06047 (noneLeft _))))) (by decide +kernel)
theorem n06048 : Solved ⟨5,0x4424221907,5,0x1000101000000000000000000⟩ :=
  smaller 0x42310 0x6543120 4 (by decide +kernel)
theorem n06051 : Solved ⟨7,0x60504824221907,3,0x0⟩ :=
  fork (s:=⟨7,0x60504824221907,3,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n06050 : Solved ⟨6,0x504824221907,4,0x1000000000000000000000000⟩ :=
  fork (s:=⟨6,0x504824221907,4,0x1000000000000000000000000⟩) (includeChild 96 n06051 (noneLeft _)) (by decide +kernel)
theorem n06052 : Solved ⟨6,0x604824221907,4,0x0⟩ :=
  fork (s:=⟨6,0x604824221907,4,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n06049 : Solved ⟨5,0x4824221907,5,0x1000100000000000000000000⟩ :=
  fork (s:=⟨5,0x4824221907,5,0x1000100000000000000000000⟩) (includeChild 80 n06050 (includeChild 96 n06052 (noneLeft _))) (by decide +kernel)
theorem n06053 : Solved ⟨5,0x5024221907,5,0x1000000000000000000000000⟩ :=
  smaller 0x43210 0x6534210 4 (by decide +kernel)
theorem n06054 : Solved ⟨5,0x6024221907,5,0x0⟩ :=
  fork (s:=⟨5,0x6024221907,5,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n05992 : Solved ⟨4,0x24221907,6,0x1000101160001010000000000⟩ :=
  fork (s:=⟨4,0x24221907,6,0x1000101160001010000000000⟩) (includeChild 40 n05993 (includeChild 48 n06036 (includeChild 65 n06037 (includeChild 66 n06038 (includeChild 68 n06048 (includeChild 72 n06049 (includeChild 80 n06053 (includeChild 96 n06054 (noneLeft _))))))))) (by decide +kernel)
theorem n06056 : Solved ⟨5,0x3028221907,5,0x1000101160000000000000000⟩ :=
  smaller 0x24301 0x6521430 3 (by decide +kernel)
theorem n06057 : Solved ⟨5,0x4128221907,5,0x1000101140000000000000000⟩ :=
  smaller 0x32410 0x5643210 2 (by decide +kernel)
theorem n06059 : Solved ⟨6,0x444228221907,4,0x1000101000000000000000000⟩ :=
  smaller 0x325410 0x5643210 3 (by decide +kernel)
theorem n06061 : Solved ⟨7,0x50484228221907,3,0x1000000000000000000000000⟩ :=
  smaller 0x3265410 0x5643210 4 (by decide +kernel)
theorem n06062 : Solved ⟨7,0x60484228221907,3,0x0⟩ :=
  fork (s:=⟨7,0x60484228221907,3,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n06060 : Solved ⟨6,0x484228221907,4,0x1000100000000000000000000⟩ :=
  fork (s:=⟨6,0x484228221907,4,0x1000100000000000000000000⟩) (includeChild 80 n06061 (includeChild 96 n06062 (noneLeft _))) (by decide +kernel)
theorem n06064 : Solved ⟨7,0x60504228221907,3,0x0⟩ :=
  fork (s:=⟨7,0x60504228221907,3,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n06063 : Solved ⟨6,0x504228221907,4,0x1000000000000000000000000⟩ :=
  fork (s:=⟨6,0x504228221907,4,0x1000000000000000000000000⟩) (includeChild 96 n06064 (noneLeft _)) (by decide +kernel)
theorem n06065 : Solved ⟨6,0x604228221907,4,0x0⟩ :=
  fork (s:=⟨6,0x604228221907,4,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n06058 : Solved ⟨5,0x4228221907,5,0x1000101100000000000000000⟩ :=
  fork (s:=⟨5,0x4228221907,5,0x1000101100000000000000000⟩) (includeChild 68 n06059 (includeChild 72 n06060 (includeChild 80 n06063 (includeChild 96 n06065 (noneLeft _))))) (by decide +kernel)
theorem n06067 : Solved ⟨6,0x484428221907,4,0x1000100000000000000000000⟩ :=
  smaller 0x452301 0x6521430 4 (by decide +kernel)
theorem n06069 : Solved ⟨7,0x60504428221907,3,0x0⟩ :=
  fork (s:=⟨7,0x60504428221907,3,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n06068 : Solved ⟨6,0x504428221907,4,0x1000000000000000000000000⟩ :=
  fork (s:=⟨6,0x504428221907,4,0x1000000000000000000000000⟩) (includeChild 96 n06069 (noneLeft _)) (by decide +kernel)
theorem n06070 : Solved ⟨6,0x604428221907,4,0x0⟩ :=
  fork (s:=⟨6,0x604428221907,4,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n06066 : Solved ⟨5,0x4428221907,5,0x1000101000000000000000000⟩ :=
  fork (s:=⟨5,0x4428221907,5,0x1000101000000000000000000⟩) (includeChild 72 n06067 (includeChild 80 n06068 (includeChild 96 n06070 (noneLeft _)))) (by decide +kernel)
theorem n06071 : Solved ⟨5,0x4828221907,5,0x1000100000000000000000000⟩ :=
  smaller 0x42301 0x6521430 4 (by decide +kernel)
theorem n06072 : Solved ⟨5,0x5028221907,5,0x1000000000000000000000000⟩ :=
  smaller 0x42301 0x6521430 4 (by decide +kernel)
theorem n06073 : Solved ⟨5,0x6028221907,5,0x0⟩ :=
  fork (s:=⟨5,0x6028221907,5,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n06055 : Solved ⟨4,0x28221907,6,0x1000101160001000000000000⟩ :=
  fork (s:=⟨4,0x28221907,6,0x1000101160001000000000000⟩) (includeChild 48 n06056 (includeChild 65 n06057 (includeChild 66 n06058 (includeChild 68 n06066 (includeChild 72 n06071 (includeChild 80 n06072 (includeChild 96 n06073 (noneLeft _)))))))) (by decide +kernel)
theorem n06074 : Solved ⟨4,0x30221907,6,0x1000101160000000000000000⟩ :=
  smaller 0x3210 0x6534210 3 (by decide +kernel)
theorem n06075 : Solved ⟨4,0x41221907,6,0x1000101140000000000000000⟩ :=
  smaller 0x2310 0x5643210 2 (by decide +kernel)
theorem n06077 : Solved ⟨5,0x4442221907,5,0x1000101000000000000000000⟩ :=
  smaller 0x24310 0x5643210 3 (by decide +kernel)
theorem n06078 : Solved ⟨5,0x4842221907,5,0x1000100000000000000000000⟩ :=
  smaller 0x24310 0x5643210 3 (by decide +kernel)
theorem n06079 : Solved ⟨5,0x5042221907,5,0x1000000000000000000000000⟩ :=
  smaller 0x24310 0x5643210 3 (by decide +kernel)
theorem n06080 : Solved ⟨5,0x6042221907,5,0x0⟩ :=
  fork (s:=⟨5,0x6042221907,5,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n06076 : Solved ⟨4,0x42221907,6,0x1000101100000000000000000⟩ :=
  fork (s:=⟨4,0x42221907,6,0x1000101100000000000000000⟩) (includeChild 68 n06077 (includeChild 72 n06078 (includeChild 80 n06079 (includeChild 96 n06080 (noneLeft _))))) (by decide +kernel)
theorem n06082 : Solved ⟨5,0x4844221907,5,0x1000100000000000000000000⟩ :=
  smaller 0x24310 0x5643120 3 (by decide +kernel)
theorem n06083 : Solved ⟨5,0x5044221907,5,0x1000000000000000000000000⟩ :=
  smaller 0x43210 0x6534210 4 (by decide +kernel)
theorem n06084 : Solved ⟨5,0x6044221907,5,0x0⟩ :=
  fork (s:=⟨5,0x6044221907,5,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n06081 : Solved ⟨4,0x44221907,6,0x1000101000000000000000000⟩ :=
  fork (s:=⟨4,0x44221907,6,0x1000101000000000000000000⟩) (includeChild 72 n06082 (includeChild 80 n06083 (includeChild 96 n06084 (noneLeft _)))) (by decide +kernel)
theorem n06086 : Solved ⟨5,0x5048221907,5,0x1000000000000000000000000⟩ :=
  smaller 0x24301 0x5621430 3 (by decide +kernel)
theorem n06087 : Solved ⟨5,0x6048221907,5,0x0⟩ :=
  fork (s:=⟨5,0x6048221907,5,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n06085 : Solved ⟨4,0x48221907,6,0x1000100000000000000000000⟩ :=
  fork (s:=⟨4,0x48221907,6,0x1000100000000000000000000⟩) (includeChild 80 n06086 (includeChild 96 n06087 (noneLeft _))) (by decide +kernel)
theorem n06088 : Solved ⟨4,0x50221907,6,0x1000000000000000000000000⟩ :=
  smaller 0x3210 0x6534210 3 (by decide +kernel)
theorem n06089 : Solved ⟨4,0x60221907,6,0x0⟩ :=
  fork (s:=⟨4,0x60221907,6,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n05991 : Solved ⟨3,0x221907,7,0x1000101160001011000000000⟩ :=
  fork (s:=⟨3,0x221907,7,0x1000101160001011000000000⟩) (includeChild 36 n05992 (includeChild 40 n06055 (includeChild 48 n06074 (includeChild 65 n06075 (includeChild 66 n06076 (includeChild 68 n06081 (includeChild 72 n06085 (includeChild 80 n06088 (includeChild 96 n06089 (noneLeft _)))))))))) (by decide +kernel)
theorem n06090 : Solved ⟨3,0x241907,7,0x1000101160001010000000000⟩ :=
  smaller 0x210 0x6543120 2 (by decide +kernel)
theorem n06091 : Solved ⟨3,0x281907,7,0x1000101160001000000000000⟩ :=
  smaller 0x201 0x6521430 2 (by decide +kernel)
theorem n06098 : Solved ⟨9,0x30242114120c2a1907,0,0x1000101160000000000000000⟩ :=
  identify 6 0xfedcba9346578210 0x6310245 (by decide +kernel)
theorem n06099 : Solved ⟨9,0x41242114120c2a1907,0,0x1000101140000000000000000⟩ :=
  identify 24 0xfedbc9a845763120 0x6451320 (by decide +kernel)
theorem n06100 : Solved ⟨9,0x42242114120c2a1907,0,0x1000101100000000000000000⟩ :=
  smaller 0x854763120 0x6453201 8 (by decide +kernel)
theorem n06101 : Solved ⟨9,0x44242114120c2a1907,0,0x1000101000000000000000000⟩ :=
  overfull 2 (by decide +kernel)
theorem n06102 : Solved ⟨9,0x48242114120c2a1907,0,0x1000100000000000000000000⟩ :=
  identify 23 0xfedbca9845673120 0x6451023 (by decide +kernel)
theorem n06103 : Solved ⟨9,0x50242114120c2a1907,0,0x1000000000000000000000000⟩ :=
  identify 34 0xfed9cba867345102 0x6053124 (by decide +kernel)
theorem n06104 : Solved ⟨9,0x60242114120c2a1907,0,0x0⟩ :=
  smaller 0x854763120 0x6453201 8 (by decide +kernel)
theorem n06097 : Solved ⟨8,0x242114120c2a1907,1,0x1000101160001000000000000⟩ :=
  fork (s:=⟨8,0x242114120c2a1907,1,0x1000101160001000000000000⟩) (includeChild 48 n06098 (includeChild 65 n06099 (includeChild 66 n06100 (includeChild 68 n06101 (includeChild 72 n06102 (includeChild 80 n06103 (includeChild 96 n06104 (noneLeft _)))))))) (by decide +kernel)
theorem n06105 : Solved ⟨8,0x302114120c2a1907,1,0x1000101160000000000000000⟩ :=
  smaller 0x76534201 0x6521430 7 (by decide +kernel)
theorem n06107 : Solved ⟨9,0x42412114120c2a1907,0,0x1000101100000000000000000⟩ :=
  identify 67 0xfedc9ba786534201 0x6524301 (by decide +kernel)
theorem n06108 : Solved ⟨9,0x44412114120c2a1907,0,0x1000101000000000000000000⟩ :=
  identify 134 0xfedcb9a876453210 0x6541320 (by decide +kernel)
theorem n06109 : Solved ⟨9,0x48412114120c2a1907,0,0x1000100000000000000000000⟩ :=
  smaller 0x876534201 0x6521430 8 (by decide +kernel)
theorem n06110 : Solved ⟨9,0x50412114120c2a1907,0,0x1000000000000000000000000⟩ :=
  smaller 0x876534201 0x6521430 8 (by decide +kernel)
theorem n06111 : Solved ⟨9,0x60412114120c2a1907,0,0x0⟩ :=
  identify 149 0xfeacb9d875346012 0x6243150 (by decide +kernel)
theorem n06106 : Solved ⟨8,0x412114120c2a1907,1,0x1000101140000000000000000⟩ :=
  fork (s:=⟨8,0x412114120c2a1907,1,0x1000101140000000000000000⟩) (includeChild 66 n06107 (includeChild 68 n06108 (includeChild 72 n06109 (includeChild 80 n06110 (includeChild 96 n06111 (noneLeft _)))))) (by decide +kernel)
theorem n06113 : Solved ⟨9,0x44422114120c2a1907,0,0x1000101000000000000000000⟩ :=
  identify 106 0xfedcb9a876543210 0x6540321 (by decide +kernel)
theorem n06114 : Solved ⟨9,0x48422114120c2a1907,0,0x1000100000000000000000000⟩ :=
  identify 62 0xfedcba9786543210 0x6542013 (by decide +kernel)
theorem n06115 : Solved ⟨9,0x50422114120c2a1907,0,0x1000000000000000000000000⟩ :=
  identify 103 0xfedca9b876354201 0x6520341 (by decide +kernel)
theorem n06116 : Solved ⟨9,0x60422114120c2a1907,0,0x0⟩ :=
  identify 151 0xfeacb9d875346012 0x6243051 (by decide +kernel)
theorem n06112 : Solved ⟨8,0x422114120c2a1907,1,0x1000101100000000000000000⟩ :=
  fork (s:=⟨8,0x422114120c2a1907,1,0x1000101100000000000000000⟩) (includeChild 68 n06113 (includeChild 72 n06114 (includeChild 80 n06115 (includeChild 96 n06116 (noneLeft _))))) (by decide +kernel)
theorem n06118 : Solved ⟨9,0x48442114120c2a1907,0,0x1000100000000000000000000⟩ :=
  smaller 0x786534201 0x6521430 7 (by decide +kernel)
theorem n06119 : Solved ⟨9,0x50442114120c2a1907,0,0x1000000000000000000000000⟩ :=
  identify 160 0xfedc9ba786345210 0x6503124 (by decide +kernel)
theorem n06120 : Solved ⟨9,0x60442114120c2a1907,0,0x0⟩ :=
  identify 156 0xfeac9bd874563021 0x6140352 (by decide +kernel)
theorem n06117 : Solved ⟨8,0x442114120c2a1907,1,0x1000101000000000000000000⟩ :=
  fork (s:=⟨8,0x442114120c2a1907,1,0x1000101000000000000000000⟩) (includeChild 72 n06118 (includeChild 80 n06119 (includeChild 96 n06120 (noneLeft _)))) (by decide +kernel)
theorem n06121 : Solved ⟨8,0x482114120c2a1907,1,0x1000100000000000000000000⟩ :=
  smaller 0x76534201 0x6521430 7 (by decide +kernel)
theorem n06122 : Solved ⟨8,0x502114120c2a1907,1,0x1000000000000000000000000⟩ :=
  smaller 0x76534201 0x6521430 7 (by decide +kernel)
theorem n06123 : Solved ⟨8,0x602114120c2a1907,1,0x0⟩ :=
  fork (s:=⟨8,0x602114120c2a1907,1,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n06096 : Solved ⟨7,0x2114120c2a1907,2,0x1000101160001001000000000⟩ :=
  fork (s:=⟨7,0x2114120c2a1907,2,0x1000101160001001000000000⟩) (includeChild 36 n06097 (includeChild 48 n06105 (includeChild 65 n06106 (includeChild 66 n06112 (includeChild 68 n06117 (includeChild 72 n06121 (includeChild 80 n06122 (includeChild 96 n06123 (noneLeft _))))))))) (by decide +kernel)
theorem n06126 : Solved ⟨9,0x41302414120c2a1907,0,0x1000101140000000000000000⟩ :=
  identify 226 0xfedcba9867345210 0x6531024 (by decide +kernel)
theorem n06127 : Solved ⟨9,0x42302414120c2a1907,0,0x1000101100000000000000000⟩ :=
  identify 29 0xfeda9cb867354102 0x6053241 (by decide +kernel)
theorem n06128 : Solved ⟨9,0x44302414120c2a1907,0,0x1000101000000000000000000⟩ :=
  overfull 2 (by decide +kernel)
theorem n06129 : Solved ⟨9,0x48302414120c2a1907,0,0x1000100000000000000000000⟩ :=
  smaller 0x867534201 0x6521430 8 (by decide +kernel)
theorem n06130 : Solved ⟨9,0x50302414120c2a1907,0,0x1000000000000000000000000⟩ :=
  overfull 4 (by decide +kernel)
theorem n06131 : Solved ⟨9,0x60302414120c2a1907,0,0x0⟩ :=
  identify 42 0xfeda9cb834567102 0x6031245 (by decide +kernel)
theorem n06125 : Solved ⟨8,0x302414120c2a1907,1,0x1000101160000000000000000⟩ :=
  fork (s:=⟨8,0x302414120c2a1907,1,0x1000101160000000000000000⟩) (includeChild 65 n06126 (includeChild 66 n06127 (includeChild 68 n06128 (includeChild 72 n06129 (includeChild 80 n06130 (includeChild 96 n06131 (noneLeft _))))))) (by decide +kernel)
theorem n06133 : Solved ⟨9,0x42412414120c2a1907,0,0x1000101100000000000000000⟩ :=
  identify 240 0xfedcba9786543210 0x6543021 (by decide +kernel)
theorem n06134 : Solved ⟨9,0x44412414120c2a1907,0,0x1000101000000000000000000⟩ :=
  overfull 2 (by decide +kernel)
theorem n06135 : Solved ⟨9,0x48412414120c2a1907,0,0x1000100000000000000000000⟩ :=
  identify 239 0xfedcba9786453210 0x6541023 (by decide +kernel)
theorem n06136 : Solved ⟨9,0x50412414120c2a1907,0,0x1000000000000000000000000⟩ :=
  identify 258 0xfedcba9786345210 0x6531024 (by decide +kernel)
theorem n06137 : Solved ⟨9,0x60412414120c2a1907,0,0x0⟩ :=
  identify 271 0xfecabd9874536120 0x6413502 (by decide +kernel)
theorem n06132 : Solved ⟨8,0x412414120c2a1907,1,0x1000101140000000000000000⟩ :=
  fork (s:=⟨8,0x412414120c2a1907,1,0x1000101140000000000000000⟩) (includeChild 66 n06133 (includeChild 68 n06134 (includeChild 72 n06135 (includeChild 80 n06136 (includeChild 96 n06137 (noneLeft _)))))) (by decide +kernel)
theorem n06139 : Solved ⟨9,0x44422414120c2a1907,0,0x1000101000000000000000000⟩ :=
  overfull 2 (by decide +kernel)
theorem n06140 : Solved ⟨9,0x48422414120c2a1907,0,0x1000100000000000000000000⟩ :=
  identify 64 0xfedca9b786543210 0x6504213 (by decide +kernel)
theorem n06141 : Solved ⟨9,0x50422414120c2a1907,0,0x1000000000000000000000000⟩ :=
  identify 120 0xfedca9b876354210 0x6503241 (by decide +kernel)
theorem n06142 : Solved ⟨9,0x60422414120c2a1907,0,0x0⟩ :=
  identify 264 0xfea9cbd875436102 0x6043521 (by decide +kernel)
theorem n06138 : Solved ⟨8,0x422414120c2a1907,1,0x1000101100000000000000000⟩ :=
  fork (s:=⟨8,0x422414120c2a1907,1,0x1000101100000000000000000⟩) (includeChild 68 n06139 (includeChild 72 n06140 (includeChild 80 n06141 (includeChild 96 n06142 (noneLeft _))))) (by decide +kernel)
theorem n06143 : Solved ⟨8,0x442414120c2a1907,1,0x1000101000000000000000000⟩ :=
  overfull 2 (by decide +kernel)
theorem n06145 : Solved ⟨9,0x50482414120c2a1907,0,0x1000000000000000000000000⟩ :=
  identify 122 0xfedca9b876453201 0x6501243 (by decide +kernel)
theorem n06146 : Solved ⟨9,0x60482414120c2a1907,0,0x0⟩ :=
  identify 255 0xfea9cbd874563102 0x6041523 (by decide +kernel)
theorem n06144 : Solved ⟨8,0x482414120c2a1907,1,0x1000100000000000000000000⟩ :=
  fork (s:=⟨8,0x482414120c2a1907,1,0x1000100000000000000000000⟩) (includeChild 80 n06145 (includeChild 96 n06146 (noneLeft _))) (by decide +kernel)
theorem n06148 : Solved ⟨9,0x60502414120c2a1907,0,0x0⟩ :=
  identify 256 0xfea9cbd873465102 0x6031524 (by decide +kernel)
theorem n06147 : Solved ⟨8,0x502414120c2a1907,1,0x1000000000000000000000000⟩ :=
  fork (s:=⟨8,0x502414120c2a1907,1,0x1000000000000000000000000⟩) (includeChild 96 n06148 (noneLeft _)) (by decide +kernel)
theorem n06149 : Solved ⟨8,0x602414120c2a1907,1,0x0⟩ :=
  fork (s:=⟨8,0x602414120c2a1907,1,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n06124 : Solved ⟨7,0x2414120c2a1907,2,0x1000101160001000000000000⟩ :=
  fork (s:=⟨7,0x2414120c2a1907,2,0x1000101160001000000000000⟩) (includeChild 48 n06125 (includeChild 65 n06132 (includeChild 66 n06138 (includeChild 68 n06143 (includeChild 72 n06144 (includeChild 80 n06147 (includeChild 96 n06149 (noneLeft _)))))))) (by decide +kernel)
theorem n06150 : Solved ⟨7,0x3014120c2a1907,2,0x1000101160000000000000000⟩ :=
  smaller 0x6534201 0x6521430 6 (by decide +kernel)
theorem n06153 : Solved ⟨9,0x44424114120c2a1907,0,0x1000101000000000000000000⟩ :=
  identify 415 0xedcfb9a687543210 0x5640321 (by decide +kernel)
theorem n06154 : Solved ⟨9,0x48424114120c2a1907,0,0x1000100000000000000000000⟩ :=
  identify 193 0xedcfba9678543210 0x5642013 (by decide +kernel)
theorem n06155 : Solved ⟨9,0x50424114120c2a1907,0,0x1000000000000000000000000⟩ :=
  identify 414 0xedcfa9b687354201 0x5620341 (by decide +kernel)
theorem n06156 : Solved ⟨9,0x60424114120c2a1907,0,0x0⟩ :=
  identify 385 0xedac9fb853467201 0x5240631 (by decide +kernel)
theorem n06152 : Solved ⟨8,0x424114120c2a1907,1,0x1000101100000000000000000⟩ :=
  fork (s:=⟨8,0x424114120c2a1907,1,0x1000101100000000000000000⟩) (includeChild 68 n06153 (includeChild 72 n06154 (includeChild 80 n06155 (includeChild 96 n06156 (noneLeft _))))) (by decide +kernel)
theorem n06158 : Solved ⟨9,0x48444114120c2a1907,0,0x1000100000000000000000000⟩ :=
  smaller 0x786534201 0x6521430 7 (by decide +kernel)
theorem n06159 : Solved ⟨9,0x50444114120c2a1907,0,0x1000000000000000000000000⟩ :=
  identify 806 0xedcf9ba678345210 0x5603124 (by decide +kernel)
theorem n06160 : Solved ⟨9,0x60444114120c2a1907,0,0x0⟩ :=
  identify 669 0xedc9fab845673210 0x5406132 (by decide +kernel)
theorem n06157 : Solved ⟨8,0x444114120c2a1907,1,0x1000101000000000000000000⟩ :=
  fork (s:=⟨8,0x444114120c2a1907,1,0x1000101000000000000000000⟩) (includeChild 72 n06158 (includeChild 80 n06159 (includeChild 96 n06160 (noneLeft _)))) (by decide +kernel)
theorem n06161 : Solved ⟨8,0x484114120c2a1907,1,0x1000100000000000000000000⟩ :=
  smaller 0x76534201 0x6521430 7 (by decide +kernel)
theorem n06162 : Solved ⟨8,0x504114120c2a1907,1,0x1000000000000000000000000⟩ :=
  smaller 0x76534201 0x6521430 7 (by decide +kernel)
theorem n06163 : Solved ⟨8,0x604114120c2a1907,1,0x0⟩ :=
  fork (s:=⟨8,0x604114120c2a1907,1,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n06151 : Solved ⟨7,0x4114120c2a1907,2,0x1000101140000000000000000⟩ :=
  fork (s:=⟨7,0x4114120c2a1907,2,0x1000101140000000000000000⟩) (includeChild 66 n06152 (includeChild 68 n06157 (includeChild 72 n06161 (includeChild 80 n06162 (includeChild 96 n06163 (noneLeft _)))))) (by decide +kernel)
theorem n06166 : Solved ⟨9,0x48444214120c2a1907,0,0x1000100000000000000000000⟩ :=
  identify 210 0xedca9fb768543210 0x5064213 (by decide +kernel)
theorem n06167 : Solved ⟨9,0x50444214120c2a1907,0,0x1000000000000000000000000⟩ :=
  identify 694 0xedca9fb786354210 0x5063241 (by decide +kernel)
theorem n06168 : Solved ⟨9,0x60444214120c2a1907,0,0x0⟩ :=
  identify 654 0xeda9cfb854763210 0x5046321 (by decide +kernel)
theorem n06165 : Solved ⟨8,0x444214120c2a1907,1,0x1000101000000000000000000⟩ :=
  fork (s:=⟨8,0x444214120c2a1907,1,0x1000101000000000000000000⟩) (includeChild 72 n06166 (includeChild 80 n06167 (includeChild 96 n06168 (noneLeft _)))) (by decide +kernel)
theorem n06170 : Solved ⟨9,0x50484214120c2a1907,0,0x1000000000000000000000000⟩ :=
  smaller 0x687534201 0x6521430 7 (by decide +kernel)
theorem n06171 : Solved ⟨9,0x60484214120c2a1907,0,0x0⟩ :=
  identify 396 0xeda9cbf854367210 0x5042613 (by decide +kernel)
theorem n06169 : Solved ⟨8,0x484214120c2a1907,1,0x1000100000000000000000000⟩ :=
  fork (s:=⟨8,0x484214120c2a1907,1,0x1000100000000000000000000⟩) (includeChild 80 n06170 (includeChild 96 n06171 (noneLeft _))) (by decide +kernel)
theorem n06173 : Solved ⟨9,0x60504214120c2a1907,0,0x0⟩ :=
  identify 643 0xeda9bfc835764201 0x5026341 (by decide +kernel)
theorem n06172 : Solved ⟨8,0x504214120c2a1907,1,0x1000000000000000000000000⟩ :=
  fork (s:=⟨8,0x504214120c2a1907,1,0x1000000000000000000000000⟩) (includeChild 96 n06173 (noneLeft _)) (by decide +kernel)
theorem n06174 : Solved ⟨8,0x604214120c2a1907,1,0x0⟩ :=
  fork (s:=⟨8,0x604214120c2a1907,1,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n06164 : Solved ⟨7,0x4214120c2a1907,2,0x1000101100000000000000000⟩ :=
  fork (s:=⟨7,0x4214120c2a1907,2,0x1000101100000000000000000⟩) (includeChild 68 n06165 (includeChild 72 n06169 (includeChild 80 n06172 (includeChild 96 n06174 (noneLeft _))))) (by decide +kernel)
theorem n06176 : Solved ⟨8,0x484414120c2a1907,1,0x1000100000000000000000000⟩ :=
  smaller 0x67534201 0x6521430 6 (by decide +kernel)
theorem n06178 : Solved ⟨9,0x60504414120c2a1907,0,0x0⟩ :=
  identify 779 0xa9edfcb867345102 0x563124 (by decide +kernel)
theorem n06177 : Solved ⟨8,0x504414120c2a1907,1,0x1000000000000000000000000⟩ :=
  fork (s:=⟨8,0x504414120c2a1907,1,0x1000000000000000000000000⟩) (includeChild 96 n06178 (noneLeft _)) (by decide +kernel)
theorem n06179 : Solved ⟨8,0x604414120c2a1907,1,0x0⟩ :=
  fork (s:=⟨8,0x604414120c2a1907,1,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n06175 : Solved ⟨7,0x4414120c2a1907,2,0x1000101000000000000000000⟩ :=
  fork (s:=⟨7,0x4414120c2a1907,2,0x1000101000000000000000000⟩) (includeChild 72 n06176 (includeChild 80 n06177 (includeChild 96 n06179 (noneLeft _)))) (by decide +kernel)
theorem n06180 : Solved ⟨7,0x4814120c2a1907,2,0x1000100000000000000000000⟩ :=
  smaller 0x6534201 0x6521430 6 (by decide +kernel)
theorem n06181 : Solved ⟨7,0x5014120c2a1907,2,0x1000000000000000000000000⟩ :=
  smaller 0x6534201 0x6521430 6 (by decide +kernel)
theorem n06182 : Solved ⟨7,0x6014120c2a1907,2,0x0⟩ :=
  fork (s:=⟨7,0x6014120c2a1907,2,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n06095 : Solved ⟨6,0x14120c2a1907,3,0x1000101160001001200000000⟩ :=
  fork (s:=⟨6,0x14120c2a1907,3,0x1000101160001001200000000⟩) (includeChild 33 n06096 (includeChild 36 n06124 (includeChild 48 n06150 (includeChild 65 n06151 (includeChild 66 n06164 (includeChild 68 n06175 (includeChild 72 n06180 (includeChild 80 n06181 (includeChild 96 n06182 (noneLeft _)))))))))) (by decide +kernel)
theorem n06184 : Solved ⟨7,0x2421120c2a1907,2,0x1000101160001000000000000⟩ :=
  smaller 0x4653120 0x6453201 5 (by decide +kernel)
theorem n06185 : Solved ⟨7,0x3021120c2a1907,2,0x1000101160000000000000000⟩ :=
  smaller 0x6534201 0x6521430 6 (by decide +kernel)
theorem n06188 : Solved ⟨9,0x44424121120c2a1907,0,0x1000101000000000000000000⟩ :=
  identify 431 0xcbedf9a458763120 0x4562310 (by decide +kernel)
theorem n06189 : Solved ⟨9,0x48424121120c2a1907,0,0x1000100000000000000000000⟩ :=
  identify 336 0xa9cbedf345876012 0x2456310 (by decide +kernel)
theorem n06190 : Solved ⟨9,0x50424121120c2a1907,0,0x1000000000000000000000000⟩ :=
  identify 338 0xa9edfcb358674021 0x2564301 (by decide +kernel)
theorem n06191 : Solved ⟨9,0x60424121120c2a1907,0,0x0⟩ :=
  smaller 0x867453120 0x6453201 8 (by decide +kernel)
theorem n06187 : Solved ⟨8,0x424121120c2a1907,1,0x1000101100000000000000000⟩ :=
  fork (s:=⟨8,0x424121120c2a1907,1,0x1000101100000000000000000⟩) (includeChild 68 n06188 (includeChild 72 n06189 (includeChild 80 n06190 (includeChild 96 n06191 (noneLeft _))))) (by decide +kernel)
theorem n06193 : Solved ⟨9,0x48444121120c2a1907,0,0x1000100000000000000000000⟩ :=
  smaller 0x786534201 0x6521430 7 (by decide +kernel)
theorem n06194 : Solved ⟨9,0x50444121120c2a1907,0,0x1000000000000000000000000⟩ :=
  identify 508 0xedacfb9573846201 0x5246310 (by decide +kernel)
theorem n06195 : Solved ⟨9,0x60444121120c2a1907,0,0x0⟩ :=
  identify 353 0xdcaef9b473856102 0x4256130 (by decide +kernel)
theorem n06192 : Solved ⟨8,0x444121120c2a1907,1,0x1000101000000000000000000⟩ :=
  fork (s:=⟨8,0x444121120c2a1907,1,0x1000101000000000000000000⟩) (includeChild 72 n06193 (includeChild 80 n06194 (includeChild 96 n06195 (noneLeft _)))) (by decide +kernel)
theorem n06196 : Solved ⟨8,0x484121120c2a1907,1,0x1000100000000000000000000⟩ :=
  smaller 0x76534201 0x6521430 7 (by decide +kernel)
theorem n06197 : Solved ⟨8,0x504121120c2a1907,1,0x1000000000000000000000000⟩ :=
  smaller 0x76534201 0x6521430 7 (by decide +kernel)
theorem n06198 : Solved ⟨8,0x604121120c2a1907,1,0x0⟩ :=
  fork (s:=⟨8,0x604121120c2a1907,1,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n06186 : Solved ⟨7,0x4121120c2a1907,2,0x1000101140000000000000000⟩ :=
  fork (s:=⟨7,0x4121120c2a1907,2,0x1000101140000000000000000⟩) (includeChild 66 n06187 (includeChild 68 n06192 (includeChild 72 n06196 (includeChild 80 n06197 (includeChild 96 n06198 (noneLeft _)))))) (by decide +kernel)
theorem n06199 : Solved ⟨7,0x4221120c2a1907,2,0x1000101100000000000000000⟩ :=
  smaller 0x6453120 0x6453201 6 (by decide +kernel)
theorem n06201 : Solved ⟨8,0x484421120c2a1907,1,0x1000100000000000000000000⟩ :=
  smaller 0x67534201 0x6521430 6 (by decide +kernel)
theorem n06203 : Solved ⟨9,0x60504421120c2a1907,0,0x0⟩ :=
  identify 326 0xfca9bde678345210 0x6310245 (by decide +kernel)
theorem n06202 : Solved ⟨8,0x504421120c2a1907,1,0x1000000000000000000000000⟩ :=
  fork (s:=⟨8,0x504421120c2a1907,1,0x1000000000000000000000000⟩) (includeChild 96 n06203 (noneLeft _)) (by decide +kernel)
theorem n06204 : Solved ⟨8,0x604421120c2a1907,1,0x0⟩ :=
  smaller 0x76453120 0x6453201 7 (by decide +kernel)
theorem n06200 : Solved ⟨7,0x4421120c2a1907,2,0x1000101000000000000000000⟩ :=
  fork (s:=⟨7,0x4421120c2a1907,2,0x1000101000000000000000000⟩) (includeChild 72 n06201 (includeChild 80 n06202 (includeChild 96 n06204 (noneLeft _)))) (by decide +kernel)
theorem n06205 : Solved ⟨7,0x4821120c2a1907,2,0x1000100000000000000000000⟩ :=
  smaller 0x6534201 0x6521430 6 (by decide +kernel)
theorem n06206 : Solved ⟨7,0x5021120c2a1907,2,0x1000000000000000000000000⟩ :=
  smaller 0x6534201 0x6521430 6 (by decide +kernel)
theorem n06207 : Solved ⟨7,0x6021120c2a1907,2,0x0⟩ :=
  smaller 0x6453120 0x6453201 6 (by decide +kernel)
theorem n06183 : Solved ⟨6,0x21120c2a1907,3,0x1000101160001001000000000⟩ :=
  fork (s:=⟨6,0x21120c2a1907,3,0x1000101160001001000000000⟩) (includeChild 36 n06184 (includeChild 48 n06185 (includeChild 65 n06186 (includeChild 66 n06199 (includeChild 68 n06200 (includeChild 72 n06205 (includeChild 80 n06206 (includeChild 96 n06207 (noneLeft _))))))))) (by decide +kernel)
theorem n06211 : Solved ⟨9,0x42413024120c2a1907,0,0x1000101100000000000000000⟩ :=
  identify 95 0xfeacdb9785364012 0x6245301 (by decide +kernel)
theorem n06212 : Solved ⟨9,0x44413024120c2a1907,0,0x1000101000000000000000000⟩ :=
  identify 152 0xfecdab9786453120 0x6451302 (by decide +kernel)
theorem n06213 : Solved ⟨9,0x48413024120c2a1907,0,0x1000100000000000000000000⟩ :=
  smaller 0x875634201 0x6521430 8 (by decide +kernel)
theorem n06214 : Solved ⟨9,0x50413024120c2a1907,0,0x1000000000000000000000000⟩ :=
  smaller 0x875634201 0x6521430 8 (by decide +kernel)
theorem n06215 : Solved ⟨9,0x60413024120c2a1907,0,0x0⟩ :=
  identify 112 0xfebdca9783546012 0x6243105 (by decide +kernel)
theorem n06210 : Solved ⟨8,0x413024120c2a1907,1,0x1000101140000000000000000⟩ :=
  fork (s:=⟨8,0x413024120c2a1907,1,0x1000101140000000000000000⟩) (includeChild 66 n06211 (includeChild 68 n06212 (includeChild 72 n06213 (includeChild 80 n06214 (includeChild 96 n06215 (noneLeft _)))))) (by decide +kernel)
theorem n06217 : Solved ⟨9,0x44423024120c2a1907,0,0x1000101000000000000000000⟩ :=
  identify 137 0xfea9dcb876543102 0x6054321 (by decide +kernel)
theorem n06218 : Solved ⟨9,0x48423024120c2a1907,0,0x1000100000000000000000000⟩ :=
  identify 125 0xfea9dcb786543102 0x6054213 (by decide +kernel)
theorem n06219 : Solved ⟨9,0x50423024120c2a1907,0,0x1000000000000000000000000⟩ :=
  identify 126 0xfea9dbc875634012 0x6052341 (by decide +kernel)
theorem n06220 : Solved ⟨9,0x60423024120c2a1907,0,0x0⟩ :=
  identify 167 0xfea9bdc873564012 0x6024351 (by decide +kernel)
theorem n06216 : Solved ⟨8,0x423024120c2a1907,1,0x1000101100000000000000000⟩ :=
  fork (s:=⟨8,0x423024120c2a1907,1,0x1000101100000000000000000⟩) (includeChild 68 n06217 (includeChild 72 n06218 (includeChild 80 n06219 (includeChild 96 n06220 (noneLeft _))))) (by decide +kernel)
theorem n06222 : Solved ⟨9,0x48443024120c2a1907,0,0x1000100000000000000000000⟩ :=
  smaller 0x785634201 0x6521430 7 (by decide +kernel)
theorem n06223 : Solved ⟨9,0x50443024120c2a1907,0,0x1000000000000000000000000⟩ :=
  identify 128 0xfea9dcb785634102 0x6053124 (by decide +kernel)
theorem n06224 : Solved ⟨9,0x60443024120c2a1907,0,0x0⟩ :=
  identify 169 0xfea9bdc874635012 0x6014352 (by decide +kernel)
theorem n06221 : Solved ⟨8,0x443024120c2a1907,1,0x1000101000000000000000000⟩ :=
  fork (s:=⟨8,0x443024120c2a1907,1,0x1000101000000000000000000⟩) (includeChild 72 n06222 (includeChild 80 n06223 (includeChild 96 n06224 (noneLeft _)))) (by decide +kernel)
theorem n06225 : Solved ⟨8,0x483024120c2a1907,1,0x1000100000000000000000000⟩ :=
  smaller 0x75634201 0x6521430 7 (by decide +kernel)
theorem n06226 : Solved ⟨8,0x503024120c2a1907,1,0x1000000000000000000000000⟩ :=
  smaller 0x75634201 0x6521430 7 (by decide +kernel)
theorem n06227 : Solved ⟨8,0x603024120c2a1907,1,0x0⟩ :=
  fork (s:=⟨8,0x603024120c2a1907,1,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n06209 : Solved ⟨7,0x3024120c2a1907,2,0x1000101160000000000000000⟩ :=
  fork (s:=⟨7,0x3024120c2a1907,2,0x1000101160000000000000000⟩) (includeChild 65 n06210 (includeChild 66 n06216 (includeChild 68 n06221 (includeChild 72 n06225 (includeChild 80 n06226 (includeChild 96 n06227 (noneLeft _))))))) (by decide +kernel)
theorem n06230 : Solved ⟨9,0x44424124120c2a1907,0,0x1000101000000000000000000⟩ :=
  identify 465 0xedcbf9a546873210 0x5460321 (by decide +kernel)
theorem n06231 : Solved ⟨9,0x48424124120c2a1907,0,0x1000100000000000000000000⟩ :=
  identify 360 0xedcbf9a546783210 0x5460213 (by decide +kernel)
theorem n06232 : Solved ⟨9,0x50424124120c2a1907,0,0x1000000000000000000000000⟩ :=
  identify 379 0xedfc9ab586743210 0x5640231 (by decide +kernel)
theorem n06233 : Solved ⟨9,0x60424124120c2a1907,0,0x0⟩ :=
  identify 506 0xdcfaeb9486753102 0x4625301 (by decide +kernel)
theorem n06229 : Solved ⟨8,0x424124120c2a1907,1,0x1000101100000000000000000⟩ :=
  fork (s:=⟨8,0x424124120c2a1907,1,0x1000101100000000000000000⟩) (includeChild 68 n06230 (includeChild 72 n06231 (includeChild 80 n06232 (includeChild 96 n06233 (noneLeft _))))) (by decide +kernel)
theorem n06235 : Solved ⟨9,0x48444124120c2a1907,0,0x1000100000000000000000000⟩ :=
  identify 452 0xedcbf9a546783210 0x5460123 (by decide +kernel)
theorem n06236 : Solved ⟨9,0x50444124120c2a1907,0,0x1000000000000000000000000⟩ :=
  identify 516 0xedfc9ab586743210 0x5640132 (by decide +kernel)
theorem n06237 : Solved ⟨9,0x60444124120c2a1907,0,0x0⟩ :=
  identify 662 0xdcfeab9486753120 0x4651302 (by decide +kernel)
theorem n06234 : Solved ⟨8,0x444124120c2a1907,1,0x1000101000000000000000000⟩ :=
  fork (s:=⟨8,0x444124120c2a1907,1,0x1000101000000000000000000⟩) (includeChild 72 n06235 (includeChild 80 n06236 (includeChild 96 n06237 (noneLeft _)))) (by decide +kernel)
theorem n06239 : Solved ⟨9,0x50484124120c2a1907,0,0x1000000000000000000000000⟩ :=
  identify 378 0xedfc9ba586743210 0x5640213 (by decide +kernel)
theorem n06240 : Solved ⟨9,0x60484124120c2a1907,0,0x0⟩ :=
  identify 348 0xdcfbea9486753102 0x4625103 (by decide +kernel)
theorem n06238 : Solved ⟨8,0x484124120c2a1907,1,0x1000100000000000000000000⟩ :=
  fork (s:=⟨8,0x484124120c2a1907,1,0x1000100000000000000000000⟩) (includeChild 80 n06239 (includeChild 96 n06240 (noneLeft _))) (by decide +kernel)
theorem n06242 : Solved ⟨9,0x60504124120c2a1907,0,0x0⟩ :=
  identify 322 0xfbcade9786354021 0x6231450 (by decide +kernel)
theorem n06241 : Solved ⟨8,0x504124120c2a1907,1,0x1000000000000000000000000⟩ :=
  fork (s:=⟨8,0x504124120c2a1907,1,0x1000000000000000000000000⟩) (includeChild 96 n06242 (noneLeft _)) (by decide +kernel)
theorem n06243 : Solved ⟨8,0x604124120c2a1907,1,0x0⟩ :=
  fork (s:=⟨8,0x604124120c2a1907,1,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n06228 : Solved ⟨7,0x4124120c2a1907,2,0x1000101140000000000000000⟩ :=
  fork (s:=⟨7,0x4124120c2a1907,2,0x1000101140000000000000000⟩) (includeChild 66 n06229 (includeChild 68 n06234 (includeChild 72 n06238 (includeChild 80 n06241 (includeChild 96 n06243 (noneLeft _)))))) (by decide +kernel)
theorem n06246 : Solved ⟨9,0x48444224120c2a1907,0,0x1000100000000000000000000⟩ :=
  identify 392 0xedcba9f547683210 0x5406213 (by decide +kernel)
theorem n06247 : Solved ⟨9,0x50444224120c2a1907,0,0x1000000000000000000000000⟩ :=
  identify 471 0xeda9fcb587643210 0x5064321 (by decide +kernel)
theorem n06248 : Solved ⟨9,0x60444224120c2a1907,0,0x0⟩ :=
  identify 1064 0xdca9feb487653102 0x4065321 (by decide +kernel)
theorem n06245 : Solved ⟨8,0x444224120c2a1907,1,0x1000101000000000000000000⟩ :=
  fork (s:=⟨8,0x444224120c2a1907,1,0x1000101000000000000000000⟩) (includeChild 72 n06246 (includeChild 80 n06247 (includeChild 96 n06248 (noneLeft _)))) (by decide +kernel)
theorem n06250 : Solved ⟨9,0x50484224120c2a1907,0,0x1000000000000000000000000⟩ :=
  identify 367 0xeda9fcb586743210 0x5064213 (by decide +kernel)
theorem n06251 : Solved ⟨9,0x60484224120c2a1907,0,0x0⟩ :=
  identify 992 0xdca9feb486753102 0x4065213 (by decide +kernel)
theorem n06249 : Solved ⟨8,0x484224120c2a1907,1,0x1000100000000000000000000⟩ :=
  fork (s:=⟨8,0x484224120c2a1907,1,0x1000100000000000000000000⟩) (includeChild 80 n06250 (includeChild 96 n06251 (noneLeft _))) (by decide +kernel)
theorem n06253 : Solved ⟨9,0x60504224120c2a1907,0,0x0⟩ :=
  identify 768 0xa9febcd876534012 0x652341 (by decide +kernel)
theorem n06252 : Solved ⟨8,0x504224120c2a1907,1,0x1000000000000000000000000⟩ :=
  fork (s:=⟨8,0x504224120c2a1907,1,0x1000000000000000000000000⟩) (includeChild 96 n06253 (noneLeft _)) (by decide +kernel)
theorem n06254 : Solved ⟨8,0x604224120c2a1907,1,0x0⟩ :=
  fork (s:=⟨8,0x604224120c2a1907,1,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n06244 : Solved ⟨7,0x4224120c2a1907,2,0x1000101100000000000000000⟩ :=
  fork (s:=⟨7,0x4224120c2a1907,2,0x1000101100000000000000000⟩) (includeChild 68 n06245 (includeChild 72 n06249 (includeChild 80 n06252 (includeChild 96 n06254 (noneLeft _))))) (by decide +kernel)
theorem n06257 : Solved ⟨9,0x50484424120c2a1907,0,0x1000000000000000000000000⟩ :=
  identify 455 0xeda9fcb586743210 0x5064123 (by decide +kernel)
theorem n06258 : Solved ⟨9,0x60484424120c2a1907,0,0x0⟩ :=
  identify 1014 0xdca9feb486753102 0x4065123 (by decide +kernel)
theorem n06256 : Solved ⟨8,0x484424120c2a1907,1,0x1000100000000000000000000⟩ :=
  fork (s:=⟨8,0x484424120c2a1907,1,0x1000100000000000000000000⟩) (includeChild 80 n06257 (includeChild 96 n06258 (noneLeft _))) (by decide +kernel)
theorem n06260 : Solved ⟨9,0x60504424120c2a1907,0,0x0⟩ :=
  identify 771 0xa9febcd876543012 0x651342 (by decide +kernel)
theorem n06259 : Solved ⟨8,0x504424120c2a1907,1,0x1000000000000000000000000⟩ :=
  fork (s:=⟨8,0x504424120c2a1907,1,0x1000000000000000000000000⟩) (includeChild 96 n06260 (noneLeft _)) (by decide +kernel)
theorem n06261 : Solved ⟨8,0x604424120c2a1907,1,0x0⟩ :=
  fork (s:=⟨8,0x604424120c2a1907,1,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n06255 : Solved ⟨7,0x4424120c2a1907,2,0x1000101000000000000000000⟩ :=
  fork (s:=⟨7,0x4424120c2a1907,2,0x1000101000000000000000000⟩) (includeChild 72 n06256 (includeChild 80 n06259 (includeChild 96 n06261 (noneLeft _)))) (by decide +kernel)
theorem n06264 : Solved ⟨9,0x60504824120c2a1907,0,0x0⟩ :=
  identify 774 0xa9efdcb857643102 0x564213 (by decide +kernel)
theorem n06263 : Solved ⟨8,0x504824120c2a1907,1,0x1000000000000000000000000⟩ :=
  fork (s:=⟨8,0x504824120c2a1907,1,0x1000000000000000000000000⟩) (includeChild 96 n06264 (noneLeft _)) (by decide +kernel)
theorem n06265 : Solved ⟨8,0x604824120c2a1907,1,0x0⟩ :=
  fork (s:=⟨8,0x604824120c2a1907,1,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n06262 : Solved ⟨7,0x4824120c2a1907,2,0x1000100000000000000000000⟩ :=
  fork (s:=⟨7,0x4824120c2a1907,2,0x1000100000000000000000000⟩) (includeChild 80 n06263 (includeChild 96 n06265 (noneLeft _))) (by decide +kernel)
theorem n06267 : Solved ⟨8,0x605024120c2a1907,1,0x0⟩ :=
  fork (s:=⟨8,0x605024120c2a1907,1,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n06266 : Solved ⟨7,0x5024120c2a1907,2,0x1000000000000000000000000⟩ :=
  fork (s:=⟨7,0x5024120c2a1907,2,0x1000000000000000000000000⟩) (includeChild 96 n06267 (noneLeft _)) (by decide +kernel)
theorem n06268 : Solved ⟨7,0x6024120c2a1907,2,0x0⟩ :=
  fork (s:=⟨7,0x6024120c2a1907,2,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n06208 : Solved ⟨6,0x24120c2a1907,3,0x1000101160001000000000000⟩ :=
  fork (s:=⟨6,0x24120c2a1907,3,0x1000101160001000000000000⟩) (includeChild 48 n06209 (includeChild 65 n06228 (includeChild 66 n06244 (includeChild 68 n06255 (includeChild 72 n06262 (includeChild 80 n06266 (includeChild 96 n06268 (noneLeft _)))))))) (by decide +kernel)
theorem n06269 : Solved ⟨6,0x30120c2a1907,3,0x1000101160000000000000000⟩ :=
  smaller 0x534201 0x6521430 5 (by decide +kernel)
theorem n06273 : Solved ⟨9,0x48444241120c2a1907,0,0x1000100000000000000000000⟩ :=
  identify 208 0xfedcba9473568210 0x5420613 (by decide +kernel)
theorem n06274 : Solved ⟨9,0x50444241120c2a1907,0,0x1000000000000000000000000⟩ :=
  identify 418 0xfedac9b378456201 0x5240361 (by decide +kernel)
theorem n06275 : Solved ⟨9,0x60444241120c2a1907,0,0x0⟩ :=
  identify 467 0xfedca9b843756210 0x5420361 (by decide +kernel)
theorem n06272 : Solved ⟨8,0x444241120c2a1907,1,0x1000101000000000000000000⟩ :=
  fork (s:=⟨8,0x444241120c2a1907,1,0x1000101000000000000000000⟩) (includeChild 72 n06273 (includeChild 80 n06274 (includeChild 96 n06275 (noneLeft _)))) (by decide +kernel)
theorem n06277 : Solved ⟨9,0x50484241120c2a1907,0,0x1000000000000000000000000⟩ :=
  smaller 0x687534201 0x6521430 7 (by decide +kernel)
theorem n06278 : Solved ⟨9,0x60484241120c2a1907,0,0x0⟩ :=
  identify 363 0xfedcba9843567210 0x5420613 (by decide +kernel)
theorem n06276 : Solved ⟨8,0x484241120c2a1907,1,0x1000100000000000000000000⟩ :=
  fork (s:=⟨8,0x484241120c2a1907,1,0x1000100000000000000000000⟩) (includeChild 80 n06277 (includeChild 96 n06278 (noneLeft _))) (by decide +kernel)
theorem n06280 : Solved ⟨9,0x60504241120c2a1907,0,0x0⟩ :=
  identify 454 0xfebad9c837456201 0x5240361 (by decide +kernel)
theorem n06279 : Solved ⟨8,0x504241120c2a1907,1,0x1000000000000000000000000⟩ :=
  fork (s:=⟨8,0x504241120c2a1907,1,0x1000000000000000000000000⟩) (includeChild 96 n06280 (noneLeft _)) (by decide +kernel)
theorem n06281 : Solved ⟨8,0x604241120c2a1907,1,0x0⟩ :=
  fork (s:=⟨8,0x604241120c2a1907,1,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n06271 : Solved ⟨7,0x4241120c2a1907,2,0x1000101100000000000000000⟩ :=
  fork (s:=⟨7,0x4241120c2a1907,2,0x1000101100000000000000000⟩) (includeChild 68 n06272 (includeChild 72 n06276 (includeChild 80 n06279 (includeChild 96 n06281 (noneLeft _))))) (by decide +kernel)
theorem n06283 : Solved ⟨8,0x484441120c2a1907,1,0x1000100000000000000000000⟩ :=
  smaller 0x67534201 0x6521430 6 (by decide +kernel)
theorem n06285 : Solved ⟨9,0x60504441120c2a1907,0,0x0⟩ :=
  identify 512 0xfebd9ca836475201 0x5240316 (by decide +kernel)
theorem n06284 : Solved ⟨8,0x504441120c2a1907,1,0x1000000000000000000000000⟩ :=
  fork (s:=⟨8,0x504441120c2a1907,1,0x1000000000000000000000000⟩) (includeChild 96 n06285 (noneLeft _)) (by decide +kernel)
theorem n06286 : Solved ⟨8,0x604441120c2a1907,1,0x0⟩ :=
  fork (s:=⟨8,0x604441120c2a1907,1,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n06282 : Solved ⟨7,0x4441120c2a1907,2,0x1000101000000000000000000⟩ :=
  fork (s:=⟨7,0x4441120c2a1907,2,0x1000101000000000000000000⟩) (includeChild 72 n06283 (includeChild 80 n06284 (includeChild 96 n06286 (noneLeft _)))) (by decide +kernel)
theorem n06287 : Solved ⟨7,0x4841120c2a1907,2,0x1000100000000000000000000⟩ :=
  smaller 0x6534201 0x6521430 6 (by decide +kernel)
theorem n06288 : Solved ⟨7,0x5041120c2a1907,2,0x1000000000000000000000000⟩ :=
  smaller 0x6534201 0x6521430 6 (by decide +kernel)
theorem n06289 : Solved ⟨7,0x6041120c2a1907,2,0x0⟩ :=
  fork (s:=⟨7,0x6041120c2a1907,2,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n06270 : Solved ⟨6,0x41120c2a1907,3,0x1000101140000000000000000⟩ :=
  fork (s:=⟨6,0x41120c2a1907,3,0x1000101140000000000000000⟩) (includeChild 66 n06271 (includeChild 68 n06282 (includeChild 72 n06287 (includeChild 80 n06288 (includeChild 96 n06289 (noneLeft _)))))) (by decide +kernel)
theorem n06293 : Solved ⟨9,0x50484442120c2a1907,0,0x1000000000000000000000000⟩ :=
  identify 221 0xfeda9cb846357210 0x5042613 (by decide +kernel)
theorem n06294 : Solved ⟨9,0x60484442120c2a1907,0,0x0⟩ :=
  identify 394 0xfedca9b846357210 0x5402613 (by decide +kernel)
theorem n06292 : Solved ⟨8,0x484442120c2a1907,1,0x1000100000000000000000000⟩ :=
  fork (s:=⟨8,0x484442120c2a1907,1,0x1000100000000000000000000⟩) (includeChild 80 n06293 (includeChild 96 n06294 (noneLeft _))) (by decide +kernel)
theorem n06296 : Solved ⟨9,0x60504442120c2a1907,0,0x0⟩ :=
  identify 490 0xfea9bdc836745201 0x5024361 (by decide +kernel)
theorem n06295 : Solved ⟨8,0x504442120c2a1907,1,0x1000000000000000000000000⟩ :=
  fork (s:=⟨8,0x504442120c2a1907,1,0x1000000000000000000000000⟩) (includeChild 96 n06296 (noneLeft _)) (by decide +kernel)
theorem n06297 : Solved ⟨8,0x604442120c2a1907,1,0x0⟩ :=
  fork (s:=⟨8,0x604442120c2a1907,1,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n06291 : Solved ⟨7,0x4442120c2a1907,2,0x1000101000000000000000000⟩ :=
  fork (s:=⟨7,0x4442120c2a1907,2,0x1000101000000000000000000⟩) (includeChild 72 n06292 (includeChild 80 n06295 (includeChild 96 n06297 (noneLeft _)))) (by decide +kernel)
theorem n06299 : Solved ⟨8,0x504842120c2a1907,1,0x1000000000000000000000000⟩ :=
  smaller 0x57634201 0x6521430 6 (by decide +kernel)
theorem n06300 : Solved ⟨8,0x604842120c2a1907,1,0x0⟩ :=
  fork (s:=⟨8,0x604842120c2a1907,1,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n06298 : Solved ⟨7,0x4842120c2a1907,2,0x1000100000000000000000000⟩ :=
  fork (s:=⟨7,0x4842120c2a1907,2,0x1000100000000000000000000⟩) (includeChild 80 n06299 (includeChild 96 n06300 (noneLeft _))) (by decide +kernel)
theorem n06302 : Solved ⟨8,0x605042120c2a1907,1,0x0⟩ :=
  fork (s:=⟨8,0x605042120c2a1907,1,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n06301 : Solved ⟨7,0x5042120c2a1907,2,0x1000000000000000000000000⟩ :=
  fork (s:=⟨7,0x5042120c2a1907,2,0x1000000000000000000000000⟩) (includeChild 96 n06302 (noneLeft _)) (by decide +kernel)
theorem n06303 : Solved ⟨7,0x6042120c2a1907,2,0x0⟩ :=
  fork (s:=⟨7,0x6042120c2a1907,2,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n06290 : Solved ⟨6,0x42120c2a1907,3,0x1000101100000000000000000⟩ :=
  fork (s:=⟨6,0x42120c2a1907,3,0x1000101100000000000000000⟩) (includeChild 68 n06291 (includeChild 72 n06298 (includeChild 80 n06301 (includeChild 96 n06303 (noneLeft _))))) (by decide +kernel)
theorem n06305 : Solved ⟨7,0x4844120c2a1907,2,0x1000100000000000000000000⟩ :=
  smaller 0x5634201 0x6521430 5 (by decide +kernel)
theorem n06307 : Solved ⟨8,0x605044120c2a1907,1,0x0⟩ :=
  fork (s:=⟨8,0x605044120c2a1907,1,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n06306 : Solved ⟨7,0x5044120c2a1907,2,0x1000000000000000000000000⟩ :=
  fork (s:=⟨7,0x5044120c2a1907,2,0x1000000000000000000000000⟩) (includeChild 96 n06307 (noneLeft _)) (by decide +kernel)
theorem n06308 : Solved ⟨7,0x6044120c2a1907,2,0x0⟩ :=
  fork (s:=⟨7,0x6044120c2a1907,2,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n06304 : Solved ⟨6,0x44120c2a1907,3,0x1000101000000000000000000⟩ :=
  fork (s:=⟨6,0x44120c2a1907,3,0x1000101000000000000000000⟩) (includeChild 72 n06305 (includeChild 80 n06306 (includeChild 96 n06308 (noneLeft _)))) (by decide +kernel)
theorem n06309 : Solved ⟨6,0x48120c2a1907,3,0x1000100000000000000000000⟩ :=
  smaller 0x534201 0x6521430 5 (by decide +kernel)
theorem n06310 : Solved ⟨6,0x50120c2a1907,3,0x1000000000000000000000000⟩ :=
  smaller 0x534201 0x6521430 5 (by decide +kernel)
theorem n06311 : Solved ⟨6,0x60120c2a1907,3,0x0⟩ :=
  fork (s:=⟨6,0x60120c2a1907,3,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n06094 : Solved ⟨5,0x120c2a1907,4,0x1000101160001001200100000⟩ :=
  fork (s:=⟨5,0x120c2a1907,4,0x1000101160001001200100000⟩) (includeChild 20 n06095 (includeChild 33 n06183 (includeChild 36 n06208 (includeChild 48 n06269 (includeChild 65 n06270 (includeChild 66 n06290 (includeChild 68 n06304 (includeChild 72 n06309 (includeChild 80 n06310 (includeChild 96 n06311 (noneLeft _))))))))))) (by decide +kernel)
end Prism.Frontier
end

section
set_option genInjectivity false
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 16384
namespace Prism.Frontier
theorem n06313 : Solved ⟨6,0x21140c2a1907,3,0x1000101160001001000000000⟩ :=
  smaller 0x453120 0x6453201 4 (by decide +kernel)
theorem n06317 : Solved ⟨9,0x42413024140c2a1907,0,0x1000101100000000000000000⟩ :=
  identify 270 0xfecdba9876453120 0x6453102 (by decide +kernel)
theorem n06318 : Solved ⟨9,0x44413024140c2a1907,0,0x1000101000000000000000000⟩ :=
  overfull 2 (by decide +kernel)
theorem n06319 : Solved ⟨9,0x48413024140c2a1907,0,0x1000100000000000000000000⟩ :=
  identify 242 0xfebacd9786453201 0x6145023 (by decide +kernel)
theorem n06320 : Solved ⟨9,0x50413024140c2a1907,0,0x1000000000000000000000000⟩ :=
  identify 265 0xfebadc9785634201 0x6153024 (by decide +kernel)
theorem n06321 : Solved ⟨9,0x60413024140c2a1907,0,0x0⟩ :=
  identify 243 0xfebadc9784635201 0x6143025 (by decide +kernel)
theorem n06316 : Solved ⟨8,0x413024140c2a1907,1,0x1000101140000000000000000⟩ :=
  fork (s:=⟨8,0x413024140c2a1907,1,0x1000101140000000000000000⟩) (includeChild 66 n06317 (includeChild 68 n06318 (includeChild 72 n06319 (includeChild 80 n06320 (includeChild 96 n06321 (noneLeft _)))))) (by decide +kernel)
theorem n06322 : Solved ⟨8,0x423024140c2a1907,1,0x1000101100000000000000000⟩ :=
  smaller 0x76453120 0x6453201 7 (by decide +kernel)
theorem n06323 : Solved ⟨8,0x443024140c2a1907,1,0x1000101000000000000000000⟩ :=
  overfull 2 (by decide +kernel)
theorem n06325 : Solved ⟨9,0x50483024140c2a1907,0,0x1000000000000000000000000⟩ :=
  identify 175 0xfea9cbd875643012 0x6015243 (by decide +kernel)
theorem n06326 : Solved ⟨9,0x60483024140c2a1907,0,0x0⟩ :=
  smaller 0x876453120 0x6453201 8 (by decide +kernel)
theorem n06324 : Solved ⟨8,0x483024140c2a1907,1,0x1000100000000000000000000⟩ :=
  fork (s:=⟨8,0x483024140c2a1907,1,0x1000100000000000000000000⟩) (includeChild 80 n06325 (includeChild 96 n06326 (noneLeft _))) (by decide +kernel)
theorem n06328 : Solved ⟨9,0x60503024140c2a1907,0,0x0⟩ :=
  identify 179 0xfecba9d783456021 0x6103245 (by decide +kernel)
theorem n06327 : Solved ⟨8,0x503024140c2a1907,1,0x1000000000000000000000000⟩ :=
  fork (s:=⟨8,0x503024140c2a1907,1,0x1000000000000000000000000⟩) (includeChild 96 n06328 (noneLeft _)) (by decide +kernel)
theorem n06329 : Solved ⟨8,0x603024140c2a1907,1,0x0⟩ :=
  smaller 0x76453120 0x6453201 7 (by decide +kernel)
theorem n06315 : Solved ⟨7,0x3024140c2a1907,2,0x1000101160000000000000000⟩ :=
  fork (s:=⟨7,0x3024140c2a1907,2,0x1000101160000000000000000⟩) (includeChild 65 n06316 (includeChild 66 n06322 (includeChild 68 n06323 (includeChild 72 n06324 (includeChild 80 n06327 (includeChild 96 n06329 (noneLeft _))))))) (by decide +kernel)
theorem n06332 : Solved ⟨9,0x44424124140c2a1907,0,0x1000101000000000000000000⟩ :=
  overfull 2 (by decide +kernel)
theorem n06333 : Solved ⟨9,0x48424124140c2a1907,0,0x1000100000000000000000000⟩ :=
  identify 450 0xcbedfa9457683120 0x4561023 (by decide +kernel)
theorem n06334 : Solved ⟨9,0x50424124140c2a1907,0,0x1000000000000000000000000⟩ :=
  identify 517 0xedfc9ba586743210 0x5640312 (by decide +kernel)
theorem n06335 : Solved ⟨9,0x60424124140c2a1907,0,0x0⟩ :=
  smaller 0x867453120 0x6453201 8 (by decide +kernel)
theorem n06331 : Solved ⟨8,0x424124140c2a1907,1,0x1000101100000000000000000⟩ :=
  fork (s:=⟨8,0x424124140c2a1907,1,0x1000101100000000000000000⟩) (includeChild 68 n06332 (includeChild 72 n06333 (includeChild 80 n06334 (includeChild 96 n06335 (noneLeft _))))) (by decide +kernel)
theorem n06336 : Solved ⟨8,0x444124140c2a1907,1,0x1000101000000000000000000⟩ :=
  overfull 2 (by decide +kernel)
theorem n06338 : Solved ⟨9,0x50484124140c2a1907,0,0x1000000000000000000000000⟩ :=
  identify 994 0xedbafc9586743201 0x5164023 (by decide +kernel)
theorem n06339 : Solved ⟨9,0x60484124140c2a1907,0,0x0⟩ :=
  identify 456 0xdcbafe9486753120 0x4165023 (by decide +kernel)
theorem n06337 : Solved ⟨8,0x484124140c2a1907,1,0x1000100000000000000000000⟩ :=
  fork (s:=⟨8,0x484124140c2a1907,1,0x1000100000000000000000000⟩) (includeChild 80 n06338 (includeChild 96 n06339 (noneLeft _))) (by decide +kernel)
theorem n06341 : Solved ⟨9,0x60504124140c2a1907,0,0x0⟩ :=
  identify 778 0xbafd9ce768435021 0x1640352 (by decide +kernel)
theorem n06340 : Solved ⟨8,0x504124140c2a1907,1,0x1000000000000000000000000⟩ :=
  fork (s:=⟨8,0x504124140c2a1907,1,0x1000000000000000000000000⟩) (includeChild 96 n06341 (noneLeft _)) (by decide +kernel)
theorem n06342 : Solved ⟨8,0x604124140c2a1907,1,0x0⟩ :=
  fork (s:=⟨8,0x604124140c2a1907,1,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n06330 : Solved ⟨7,0x4124140c2a1907,2,0x1000101140000000000000000⟩ :=
  fork (s:=⟨7,0x4124140c2a1907,2,0x1000101140000000000000000⟩) (includeChild 66 n06331 (includeChild 68 n06336 (includeChild 72 n06337 (includeChild 80 n06340 (includeChild 96 n06342 (noneLeft _)))))) (by decide +kernel)
theorem n06343 : Solved ⟨7,0x4224140c2a1907,2,0x1000101100000000000000000⟩ :=
  smaller 0x6453120 0x6453201 6 (by decide +kernel)
theorem n06344 : Solved ⟨7,0x4424140c2a1907,2,0x1000101000000000000000000⟩ :=
  overfull 2 (by decide +kernel)
theorem n06347 : Solved ⟨9,0x60504824140c2a1907,0,0x0⟩ :=
  identify 1024 0xcba9fde786453021 0x1064532 (by decide +kernel)
theorem n06346 : Solved ⟨8,0x504824140c2a1907,1,0x1000000000000000000000000⟩ :=
  fork (s:=⟨8,0x504824140c2a1907,1,0x1000000000000000000000000⟩) (includeChild 96 n06347 (noneLeft _)) (by decide +kernel)
theorem n06348 : Solved ⟨8,0x604824140c2a1907,1,0x0⟩ :=
  smaller 0x76453120 0x6453201 7 (by decide +kernel)
theorem n06345 : Solved ⟨7,0x4824140c2a1907,2,0x1000100000000000000000000⟩ :=
  fork (s:=⟨7,0x4824140c2a1907,2,0x1000100000000000000000000⟩) (includeChild 80 n06346 (includeChild 96 n06348 (noneLeft _))) (by decide +kernel)
theorem n06350 : Solved ⟨8,0x605024140c2a1907,1,0x0⟩ :=
  fork (s:=⟨8,0x605024140c2a1907,1,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n06349 : Solved ⟨7,0x5024140c2a1907,2,0x1000000000000000000000000⟩ :=
  fork (s:=⟨7,0x5024140c2a1907,2,0x1000000000000000000000000⟩) (includeChild 96 n06350 (noneLeft _)) (by decide +kernel)
theorem n06351 : Solved ⟨7,0x6024140c2a1907,2,0x0⟩ :=
  smaller 0x6453120 0x6453201 6 (by decide +kernel)
theorem n06314 : Solved ⟨6,0x24140c2a1907,3,0x1000101160001000000000000⟩ :=
  fork (s:=⟨6,0x24140c2a1907,3,0x1000101160001000000000000⟩) (includeChild 48 n06315 (includeChild 65 n06330 (includeChild 66 n06343 (includeChild 68 n06344 (includeChild 72 n06345 (includeChild 80 n06349 (includeChild 96 n06351 (noneLeft _)))))))) (by decide +kernel)
theorem n06355 : Solved ⟨9,0x44424130140c2a1907,0,0x1000101000000000000000000⟩ :=
  identify 663 0xedf9cba567843210 0x5604312 (by decide +kernel)
theorem n06356 : Solved ⟨9,0x48424130140c2a1907,0,0x1000100000000000000000000⟩ :=
  identify 350 0xedfb9ca567843201 0x5620413 (by decide +kernel)
theorem n06357 : Solved ⟨9,0x50424130140c2a1907,0,0x1000000000000000000000000⟩ :=
  identify 507 0xedfb9ca567834201 0x5620314 (by decide +kernel)
theorem n06358 : Solved ⟨9,0x60424130140c2a1907,0,0x0⟩ :=
  identify 315 0xfbdcea9876435012 0x6243510 (by decide +kernel)
theorem n06354 : Solved ⟨8,0x424130140c2a1907,1,0x1000101100000000000000000⟩ :=
  fork (s:=⟨8,0x424130140c2a1907,1,0x1000101100000000000000000⟩) (includeChild 68 n06355 (includeChild 72 n06356 (includeChild 80 n06357 (includeChild 96 n06358 (noneLeft _))))) (by decide +kernel)
theorem n06360 : Solved ⟨9,0x48444130140c2a1907,0,0x1000100000000000000000000⟩ :=
  identify 1016 0xedbaf9c567843201 0x5160423 (by decide +kernel)
theorem n06361 : Solved ⟨9,0x50444130140c2a1907,0,0x1000000000000000000000000⟩ :=
  identify 1068 0xedbaf9c567834201 0x5160324 (by decide +kernel)
theorem n06362 : Solved ⟨9,0x60444130140c2a1907,0,0x0⟩ :=
  identify 757 0xbafd9ce687543021 0x1640352 (by decide +kernel)
theorem n06359 : Solved ⟨8,0x444130140c2a1907,1,0x1000101000000000000000000⟩ :=
  fork (s:=⟨8,0x444130140c2a1907,1,0x1000101000000000000000000⟩) (includeChild 72 n06360 (includeChild 80 n06361 (includeChild 96 n06362 (noneLeft _)))) (by decide +kernel)
theorem n06364 : Solved ⟨9,0x50484130140c2a1907,0,0x1000000000000000000000000⟩ :=
  identify 1003 0xedbafc9568743201 0x5162043 (by decide +kernel)
theorem n06365 : Solved ⟨9,0x60484130140c2a1907,0,0x0⟩ :=
  identify 755 0xbafdec9867543201 0x1645203 (by decide +kernel)
theorem n06363 : Solved ⟨8,0x484130140c2a1907,1,0x1000100000000000000000000⟩ :=
  fork (s:=⟨8,0x484130140c2a1907,1,0x1000100000000000000000000⟩) (includeChild 80 n06364 (includeChild 96 n06365 (noneLeft _))) (by decide +kernel)
theorem n06367 : Solved ⟨9,0x60504130140c2a1907,0,0x0⟩ :=
  identify 919 0xbafcde9867345021 0x1623504 (by decide +kernel)
theorem n06366 : Solved ⟨8,0x504130140c2a1907,1,0x1000000000000000000000000⟩ :=
  fork (s:=⟨8,0x504130140c2a1907,1,0x1000000000000000000000000⟩) (includeChild 96 n06367 (noneLeft _)) (by decide +kernel)
theorem n06368 : Solved ⟨8,0x604130140c2a1907,1,0x0⟩ :=
  fork (s:=⟨8,0x604130140c2a1907,1,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n06353 : Solved ⟨7,0x4130140c2a1907,2,0x1000101140000000000000000⟩ :=
  fork (s:=⟨7,0x4130140c2a1907,2,0x1000101140000000000000000⟩) (includeChild 66 n06354 (includeChild 68 n06359 (includeChild 72 n06363 (includeChild 80 n06366 (includeChild 96 n06368 (noneLeft _)))))) (by decide +kernel)
theorem n06371 : Solved ⟨9,0x48444230140c2a1907,0,0x1000100000000000000000000⟩ :=
  identify 627 0xeda9fcb567843210 0x5064123 (by decide +kernel)
theorem n06372 : Solved ⟨9,0x50444230140c2a1907,0,0x1000000000000000000000000⟩ :=
  identify 763 0xa9edfcb567834102 0x563124 (by decide +kernel)
theorem n06373 : Solved ⟨9,0x60444230140c2a1907,0,0x0⟩ :=
  identify 777 0xa9febdc867543012 0x651432 (by decide +kernel)
theorem n06370 : Solved ⟨8,0x444230140c2a1907,1,0x1000101000000000000000000⟩ :=
  fork (s:=⟨8,0x444230140c2a1907,1,0x1000101000000000000000000⟩) (includeChild 72 n06371 (includeChild 80 n06372 (includeChild 96 n06373 (noneLeft _)))) (by decide +kernel)
theorem n06375 : Solved ⟨9,0x50484230140c2a1907,0,0x1000000000000000000000000⟩ :=
  identify 470 0xeda9fcb568743201 0x5062143 (by decide +kernel)
theorem n06376 : Solved ⟨9,0x60484230140c2a1907,0,0x0⟩ :=
  identify 766 0xa9fedcb867543102 0x654213 (by decide +kernel)
theorem n06374 : Solved ⟨8,0x484230140c2a1907,1,0x1000100000000000000000000⟩ :=
  fork (s:=⟨8,0x484230140c2a1907,1,0x1000100000000000000000000⟩) (includeChild 80 n06375 (includeChild 96 n06376 (noneLeft _))) (by decide +kernel)
theorem n06378 : Solved ⟨9,0x60504230140c2a1907,0,0x0⟩ :=
  identify 769 0xa9fedcb867534102 0x653214 (by decide +kernel)
theorem n06377 : Solved ⟨8,0x504230140c2a1907,1,0x1000000000000000000000000⟩ :=
  fork (s:=⟨8,0x504230140c2a1907,1,0x1000000000000000000000000⟩) (includeChild 96 n06378 (noneLeft _)) (by decide +kernel)
theorem n06379 : Solved ⟨8,0x604230140c2a1907,1,0x0⟩ :=
  fork (s:=⟨8,0x604230140c2a1907,1,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n06369 : Solved ⟨7,0x4230140c2a1907,2,0x1000101100000000000000000⟩ :=
  fork (s:=⟨7,0x4230140c2a1907,2,0x1000101100000000000000000⟩) (includeChild 68 n06370 (includeChild 72 n06374 (includeChild 80 n06377 (includeChild 96 n06379 (noneLeft _))))) (by decide +kernel)
theorem n06382 : Solved ⟨9,0x50484430140c2a1907,0,0x1000000000000000000000000⟩ :=
  identify 896 0xeda9cbf568743201 0x5016243 (by decide +kernel)
theorem n06383 : Solved ⟨9,0x60484430140c2a1907,0,0x0⟩ :=
  identify 1022 0xcba9fde876543021 0x1064532 (by decide +kernel)
theorem n06381 : Solved ⟨8,0x484430140c2a1907,1,0x1000100000000000000000000⟩ :=
  fork (s:=⟨8,0x484430140c2a1907,1,0x1000100000000000000000000⟩) (includeChild 80 n06382 (includeChild 96 n06383 (noneLeft _))) (by decide +kernel)
theorem n06385 : Solved ⟨9,0x60504430140c2a1907,0,0x0⟩ :=
  identify 1029 0xa9cbfed876534012 0x165342 (by decide +kernel)
theorem n06384 : Solved ⟨8,0x504430140c2a1907,1,0x1000000000000000000000000⟩ :=
  fork (s:=⟨8,0x504430140c2a1907,1,0x1000000000000000000000000⟩) (includeChild 96 n06385 (noneLeft _)) (by decide +kernel)
theorem n06386 : Solved ⟨8,0x604430140c2a1907,1,0x0⟩ :=
  fork (s:=⟨8,0x604430140c2a1907,1,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n06380 : Solved ⟨7,0x4430140c2a1907,2,0x1000101000000000000000000⟩ :=
  fork (s:=⟨7,0x4430140c2a1907,2,0x1000101000000000000000000⟩) (includeChild 72 n06381 (includeChild 80 n06384 (includeChild 96 n06386 (noneLeft _)))) (by decide +kernel)
theorem n06389 : Solved ⟨9,0x60504830140c2a1907,0,0x0⟩ :=
  identify 1072 0xa9cbfed876543012 0x165243 (by decide +kernel)
theorem n06388 : Solved ⟨8,0x504830140c2a1907,1,0x1000000000000000000000000⟩ :=
  fork (s:=⟨8,0x504830140c2a1907,1,0x1000000000000000000000000⟩) (includeChild 96 n06389 (noneLeft _)) (by decide +kernel)
theorem n06390 : Solved ⟨8,0x604830140c2a1907,1,0x0⟩ :=
  fork (s:=⟨8,0x604830140c2a1907,1,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n06387 : Solved ⟨7,0x4830140c2a1907,2,0x1000100000000000000000000⟩ :=
  fork (s:=⟨7,0x4830140c2a1907,2,0x1000100000000000000000000⟩) (includeChild 80 n06388 (includeChild 96 n06390 (noneLeft _))) (by decide +kernel)
theorem n06392 : Solved ⟨8,0x605030140c2a1907,1,0x0⟩ :=
  fork (s:=⟨8,0x605030140c2a1907,1,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n06391 : Solved ⟨7,0x5030140c2a1907,2,0x1000000000000000000000000⟩ :=
  fork (s:=⟨7,0x5030140c2a1907,2,0x1000000000000000000000000⟩) (includeChild 96 n06392 (noneLeft _)) (by decide +kernel)
theorem n06393 : Solved ⟨7,0x6030140c2a1907,2,0x0⟩ :=
  fork (s:=⟨7,0x6030140c2a1907,2,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n06352 : Solved ⟨6,0x30140c2a1907,3,0x1000101160000000000000000⟩ :=
  fork (s:=⟨6,0x30140c2a1907,3,0x1000101160000000000000000⟩) (includeChild 65 n06353 (includeChild 66 n06369 (includeChild 68 n06380 (includeChild 72 n06387 (includeChild 80 n06391 (includeChild 96 n06393 (noneLeft _))))))) (by decide +kernel)
theorem n06397 : Solved ⟨9,0x48444241140c2a1907,0,0x1000100000000000000000000⟩ :=
  identify 699 0xfedcb9a456783210 0x5401623 (by decide +kernel)
theorem n06398 : Solved ⟨9,0x50444241140c2a1907,0,0x1000000000000000000000000⟩ :=
  identify 810 0xfedc9ab845637210 0x5401362 (by decide +kernel)
theorem n06399 : Solved ⟨9,0x60444241140c2a1907,0,0x0⟩ :=
  identify 831 0xdcfea9b486537120 0x4510362 (by decide +kernel)
theorem n06396 : Solved ⟨8,0x444241140c2a1907,1,0x1000101000000000000000000⟩ :=
  fork (s:=⟨8,0x444241140c2a1907,1,0x1000101000000000000000000⟩) (includeChild 72 n06397 (includeChild 80 n06398 (includeChild 96 n06399 (noneLeft _)))) (by decide +kernel)
theorem n06401 : Solved ⟨9,0x50484241140c2a1907,0,0x1000000000000000000000000⟩ :=
  identify 421 0xfedcb9a483567210 0x5420163 (by decide +kernel)
theorem n06402 : Solved ⟨9,0x60484241140c2a1907,0,0x0⟩ :=
  identify 480 0xfedcb9a843567210 0x5420163 (by decide +kernel)
theorem n06400 : Solved ⟨8,0x484241140c2a1907,1,0x1000100000000000000000000⟩ :=
  fork (s:=⟨8,0x484241140c2a1907,1,0x1000100000000000000000000⟩) (includeChild 80 n06401 (includeChild 96 n06402 (noneLeft _))) (by decide +kernel)
theorem n06404 : Solved ⟨9,0x60504241140c2a1907,0,0x0⟩ :=
  identify 524 0xfedb9ac847356210 0x5420136 (by decide +kernel)
theorem n06403 : Solved ⟨8,0x504241140c2a1907,1,0x1000000000000000000000000⟩ :=
  fork (s:=⟨8,0x504241140c2a1907,1,0x1000000000000000000000000⟩) (includeChild 96 n06404 (noneLeft _)) (by decide +kernel)
theorem n06405 : Solved ⟨8,0x604241140c2a1907,1,0x0⟩ :=
  fork (s:=⟨8,0x604241140c2a1907,1,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n06395 : Solved ⟨7,0x4241140c2a1907,2,0x1000101100000000000000000⟩ :=
  fork (s:=⟨7,0x4241140c2a1907,2,0x1000101100000000000000000⟩) (includeChild 68 n06396 (includeChild 72 n06400 (includeChild 80 n06403 (includeChild 96 n06405 (noneLeft _))))) (by decide +kernel)
theorem n06408 : Solved ⟨9,0x50484441140c2a1907,0,0x1000000000000000000000000⟩ :=
  identify 976 0xfedbac9845673201 0x5140623 (by decide +kernel)
theorem n06409 : Solved ⟨9,0x60484441140c2a1907,0,0x0⟩ :=
  identify 735 0xdcfeba9485673120 0x4510623 (by decide +kernel)
theorem n06407 : Solved ⟨8,0x484441140c2a1907,1,0x1000100000000000000000000⟩ :=
  fork (s:=⟨8,0x484441140c2a1907,1,0x1000100000000000000000000⟩) (includeChild 80 n06408 (includeChild 96 n06409 (noneLeft _))) (by decide +kernel)
theorem n06411 : Solved ⟨9,0x60504441140c2a1907,0,0x0⟩ :=
  identify 1070 0xfebad9c847536201 0x5140326 (by decide +kernel)
theorem n06410 : Solved ⟨8,0x504441140c2a1907,1,0x1000000000000000000000000⟩ :=
  fork (s:=⟨8,0x504441140c2a1907,1,0x1000000000000000000000000⟩) (includeChild 96 n06411 (noneLeft _)) (by decide +kernel)
theorem n06412 : Solved ⟨8,0x604441140c2a1907,1,0x0⟩ :=
  fork (s:=⟨8,0x604441140c2a1907,1,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n06406 : Solved ⟨7,0x4441140c2a1907,2,0x1000101000000000000000000⟩ :=
  fork (s:=⟨7,0x4441140c2a1907,2,0x1000101000000000000000000⟩) (includeChild 72 n06407 (includeChild 80 n06410 (includeChild 96 n06412 (noneLeft _)))) (by decide +kernel)
theorem n06415 : Solved ⟨9,0x60504841140c2a1907,0,0x0⟩ :=
  identify 1006 0xfebadc9847356201 0x5142063 (by decide +kernel)
theorem n06414 : Solved ⟨8,0x504841140c2a1907,1,0x1000000000000000000000000⟩ :=
  fork (s:=⟨8,0x504841140c2a1907,1,0x1000000000000000000000000⟩) (includeChild 96 n06415 (noneLeft _)) (by decide +kernel)
theorem n06416 : Solved ⟨8,0x604841140c2a1907,1,0x0⟩ :=
  fork (s:=⟨8,0x604841140c2a1907,1,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n06413 : Solved ⟨7,0x4841140c2a1907,2,0x1000100000000000000000000⟩ :=
  fork (s:=⟨7,0x4841140c2a1907,2,0x1000100000000000000000000⟩) (includeChild 80 n06414 (includeChild 96 n06416 (noneLeft _))) (by decide +kernel)
theorem n06418 : Solved ⟨8,0x605041140c2a1907,1,0x0⟩ :=
  fork (s:=⟨8,0x605041140c2a1907,1,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n06417 : Solved ⟨7,0x5041140c2a1907,2,0x1000000000000000000000000⟩ :=
  fork (s:=⟨7,0x5041140c2a1907,2,0x1000000000000000000000000⟩) (includeChild 96 n06418 (noneLeft _)) (by decide +kernel)
theorem n06419 : Solved ⟨7,0x6041140c2a1907,2,0x0⟩ :=
  fork (s:=⟨7,0x6041140c2a1907,2,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n06394 : Solved ⟨6,0x41140c2a1907,3,0x1000101140000000000000000⟩ :=
  fork (s:=⟨6,0x41140c2a1907,3,0x1000101140000000000000000⟩) (includeChild 66 n06395 (includeChild 68 n06406 (includeChild 72 n06413 (includeChild 80 n06417 (includeChild 96 n06419 (noneLeft _)))))) (by decide +kernel)
theorem n06423 : Solved ⟨9,0x50484442140c2a1907,0,0x1000000000000000000000000⟩ :=
  identify 703 0xfeda9cb845673210 0x5041623 (by decide +kernel)
theorem n06424 : Solved ⟨9,0x60484442140c2a1907,0,0x0⟩ :=
  identify 736 0xfedca9b845637210 0x5401263 (by decide +kernel)
theorem n06422 : Solved ⟨8,0x484442140c2a1907,1,0x1000100000000000000000000⟩ :=
  fork (s:=⟨8,0x484442140c2a1907,1,0x1000100000000000000000000⟩) (includeChild 80 n06423 (includeChild 96 n06424 (noneLeft _))) (by decide +kernel)
theorem n06426 : Solved ⟨9,0x60504442140c2a1907,0,0x0⟩ :=
  identify 838 0xfea9dbc847536210 0x5041326 (by decide +kernel)
theorem n06425 : Solved ⟨8,0x504442140c2a1907,1,0x1000000000000000000000000⟩ :=
  fork (s:=⟨8,0x504442140c2a1907,1,0x1000000000000000000000000⟩) (includeChild 96 n06426 (noneLeft _)) (by decide +kernel)
theorem n06427 : Solved ⟨8,0x604442140c2a1907,1,0x0⟩ :=
  fork (s:=⟨8,0x604442140c2a1907,1,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n06421 : Solved ⟨7,0x4442140c2a1907,2,0x1000101000000000000000000⟩ :=
  fork (s:=⟨7,0x4442140c2a1907,2,0x1000101000000000000000000⟩) (includeChild 72 n06422 (includeChild 80 n06425 (includeChild 96 n06427 (noneLeft _)))) (by decide +kernel)
theorem n06430 : Solved ⟨9,0x60504842140c2a1907,0,0x0⟩ :=
  identify 491 0xfea9dcb847356210 0x5042163 (by decide +kernel)
theorem n06429 : Solved ⟨8,0x504842140c2a1907,1,0x1000000000000000000000000⟩ :=
  fork (s:=⟨8,0x504842140c2a1907,1,0x1000000000000000000000000⟩) (includeChild 96 n06430 (noneLeft _)) (by decide +kernel)
theorem n06431 : Solved ⟨8,0x604842140c2a1907,1,0x0⟩ :=
  fork (s:=⟨8,0x604842140c2a1907,1,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n06428 : Solved ⟨7,0x4842140c2a1907,2,0x1000100000000000000000000⟩ :=
  fork (s:=⟨7,0x4842140c2a1907,2,0x1000100000000000000000000⟩) (includeChild 80 n06429 (includeChild 96 n06431 (noneLeft _))) (by decide +kernel)
theorem n06433 : Solved ⟨8,0x605042140c2a1907,1,0x0⟩ :=
  fork (s:=⟨8,0x605042140c2a1907,1,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n06432 : Solved ⟨7,0x5042140c2a1907,2,0x1000000000000000000000000⟩ :=
  fork (s:=⟨7,0x5042140c2a1907,2,0x1000000000000000000000000⟩) (includeChild 96 n06433 (noneLeft _)) (by decide +kernel)
theorem n06434 : Solved ⟨7,0x6042140c2a1907,2,0x0⟩ :=
  fork (s:=⟨7,0x6042140c2a1907,2,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n06420 : Solved ⟨6,0x42140c2a1907,3,0x1000101100000000000000000⟩ :=
  fork (s:=⟨6,0x42140c2a1907,3,0x1000101100000000000000000⟩) (includeChild 68 n06421 (includeChild 72 n06428 (includeChild 80 n06432 (includeChild 96 n06434 (noneLeft _))))) (by decide +kernel)
theorem n06438 : Solved ⟨9,0x60504844140c2a1907,0,0x0⟩ :=
  identify 898 0xfea9cbd847536201 0x5014263 (by decide +kernel)
theorem n06437 : Solved ⟨8,0x504844140c2a1907,1,0x1000000000000000000000000⟩ :=
  fork (s:=⟨8,0x504844140c2a1907,1,0x1000000000000000000000000⟩) (includeChild 96 n06438 (noneLeft _)) (by decide +kernel)
theorem n06439 : Solved ⟨8,0x604844140c2a1907,1,0x0⟩ :=
  fork (s:=⟨8,0x604844140c2a1907,1,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n06436 : Solved ⟨7,0x4844140c2a1907,2,0x1000100000000000000000000⟩ :=
  fork (s:=⟨7,0x4844140c2a1907,2,0x1000100000000000000000000⟩) (includeChild 80 n06437 (includeChild 96 n06439 (noneLeft _))) (by decide +kernel)
theorem n06441 : Solved ⟨8,0x605044140c2a1907,1,0x0⟩ :=
  fork (s:=⟨8,0x605044140c2a1907,1,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n06440 : Solved ⟨7,0x5044140c2a1907,2,0x1000000000000000000000000⟩ :=
  fork (s:=⟨7,0x5044140c2a1907,2,0x1000000000000000000000000⟩) (includeChild 96 n06441 (noneLeft _)) (by decide +kernel)
theorem n06442 : Solved ⟨7,0x6044140c2a1907,2,0x0⟩ :=
  fork (s:=⟨7,0x6044140c2a1907,2,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n06435 : Solved ⟨6,0x44140c2a1907,3,0x1000101000000000000000000⟩ :=
  fork (s:=⟨6,0x44140c2a1907,3,0x1000101000000000000000000⟩) (includeChild 72 n06436 (includeChild 80 n06440 (includeChild 96 n06442 (noneLeft _)))) (by decide +kernel)
theorem n06445 : Solved ⟨8,0x605048140c2a1907,1,0x0⟩ :=
  fork (s:=⟨8,0x605048140c2a1907,1,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n06444 : Solved ⟨7,0x5048140c2a1907,2,0x1000000000000000000000000⟩ :=
  fork (s:=⟨7,0x5048140c2a1907,2,0x1000000000000000000000000⟩) (includeChild 96 n06445 (noneLeft _)) (by decide +kernel)
theorem n06446 : Solved ⟨7,0x6048140c2a1907,2,0x0⟩ :=
  fork (s:=⟨7,0x6048140c2a1907,2,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n06443 : Solved ⟨6,0x48140c2a1907,3,0x1000100000000000000000000⟩ :=
  fork (s:=⟨6,0x48140c2a1907,3,0x1000100000000000000000000⟩) (includeChild 80 n06444 (includeChild 96 n06446 (noneLeft _))) (by decide +kernel)
theorem n06448 : Solved ⟨7,0x6050140c2a1907,2,0x0⟩ :=
  fork (s:=⟨7,0x6050140c2a1907,2,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n06447 : Solved ⟨6,0x50140c2a1907,3,0x1000000000000000000000000⟩ :=
  fork (s:=⟨6,0x50140c2a1907,3,0x1000000000000000000000000⟩) (includeChild 96 n06448 (noneLeft _)) (by decide +kernel)
theorem n06449 : Solved ⟨6,0x60140c2a1907,3,0x0⟩ :=
  fork (s:=⟨6,0x60140c2a1907,3,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n06312 : Solved ⟨5,0x140c2a1907,4,0x1000101160001001200000000⟩ :=
  fork (s:=⟨5,0x140c2a1907,4,0x1000101160001001200000000⟩) (includeChild 33 n06313 (includeChild 36 n06314 (includeChild 48 n06352 (includeChild 65 n06394 (includeChild 66 n06420 (includeChild 68 n06435 (includeChild 72 n06443 (includeChild 80 n06447 (includeChild 96 n06449 (noneLeft _)))))))))) (by decide +kernel)
theorem n06450 : Solved ⟨5,0x210c2a1907,4,0x1000101160001001000000000⟩ :=
  smaller 0x43120 0x6453201 4 (by decide +kernel)
theorem n06451 : Solved ⟨5,0x240c2a1907,4,0x1000101160001000000000000⟩ :=
  smaller 0x43120 0x6453201 4 (by decide +kernel)
theorem n06456 : Solved ⟨9,0x48444241300c2a1907,0,0x1000100000000000000000000⟩ :=
  identify 962 0xdcfeba9473658120 0x4521063 (by decide +kernel)
theorem n06457 : Solved ⟨9,0x50444241300c2a1907,0,0x1000000000000000000000000⟩ :=
  identify 670 0xfeb9dca437586201 0x5204316 (by decide +kernel)
theorem n06458 : Solved ⟨9,0x60444241300c2a1907,0,0x0⟩ :=
  smaller 0x875643120 0x6453201 8 (by decide +kernel)
theorem n06455 : Solved ⟨8,0x444241300c2a1907,1,0x1000101000000000000000000⟩ :=
  fork (s:=⟨8,0x444241300c2a1907,1,0x1000101000000000000000000⟩) (includeChild 72 n06456 (includeChild 80 n06457 (includeChild 96 n06458 (noneLeft _)))) (by decide +kernel)
theorem n06460 : Solved ⟨9,0x50484241300c2a1907,0,0x1000000000000000000000000⟩ :=
  identify 647 0xfecb9da435867201 0x5204163 (by decide +kernel)
theorem n06461 : Solved ⟨9,0x60484241300c2a1907,0,0x0⟩ :=
  smaller 0x875643120 0x6453201 8 (by decide +kernel)
theorem n06459 : Solved ⟨8,0x484241300c2a1907,1,0x1000100000000000000000000⟩ :=
  fork (s:=⟨8,0x484241300c2a1907,1,0x1000100000000000000000000⟩) (includeChild 80 n06460 (includeChild 96 n06461 (noneLeft _))) (by decide +kernel)
theorem n06463 : Solved ⟨9,0x60504241300c2a1907,0,0x0⟩ :=
  identify 666 0xcbefda9347865012 0x2453106 (by decide +kernel)
theorem n06462 : Solved ⟨8,0x504241300c2a1907,1,0x1000000000000000000000000⟩ :=
  fork (s:=⟨8,0x504241300c2a1907,1,0x1000000000000000000000000⟩) (includeChild 96 n06463 (noneLeft _)) (by decide +kernel)
theorem n06464 : Solved ⟨8,0x604241300c2a1907,1,0x0⟩ :=
  smaller 0x75643120 0x6453201 7 (by decide +kernel)
theorem n06454 : Solved ⟨7,0x4241300c2a1907,2,0x1000101100000000000000000⟩ :=
  fork (s:=⟨7,0x4241300c2a1907,2,0x1000101100000000000000000⟩) (includeChild 68 n06455 (includeChild 72 n06459 (includeChild 80 n06462 (includeChild 96 n06464 (noneLeft _))))) (by decide +kernel)
theorem n06467 : Solved ⟨9,0x50484441300c2a1907,0,0x1000000000000000000000000⟩ :=
  identify 1019 0xfebac9d463587201 0x5120463 (by decide +kernel)
theorem n06468 : Solved ⟨9,0x60484441300c2a1907,0,0x0⟩ :=
  identify 655 0xedbacf9463857102 0x4125063 (by decide +kernel)
theorem n06466 : Solved ⟨8,0x484441300c2a1907,1,0x1000100000000000000000000⟩ :=
  fork (s:=⟨8,0x484441300c2a1907,1,0x1000100000000000000000000⟩) (includeChild 80 n06467 (includeChild 96 n06468 (noneLeft _))) (by decide +kernel)
theorem n06470 : Solved ⟨9,0x60504441300c2a1907,0,0x0⟩ :=
  identify 921 0xbaecfd9473685021 0x1425306 (by decide +kernel)
theorem n06469 : Solved ⟨8,0x504441300c2a1907,1,0x1000000000000000000000000⟩ :=
  fork (s:=⟨8,0x504441300c2a1907,1,0x1000000000000000000000000⟩) (includeChild 96 n06470 (noneLeft _)) (by decide +kernel)
theorem n06471 : Solved ⟨8,0x604441300c2a1907,1,0x0⟩ :=
  fork (s:=⟨8,0x604441300c2a1907,1,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n06465 : Solved ⟨7,0x4441300c2a1907,2,0x1000101000000000000000000⟩ :=
  fork (s:=⟨7,0x4441300c2a1907,2,0x1000101000000000000000000⟩) (includeChild 72 n06466 (includeChild 80 n06469 (includeChild 96 n06471 (noneLeft _)))) (by decide +kernel)
theorem n06474 : Solved ⟨9,0x60504841300c2a1907,0,0x0⟩ :=
  identify 1066 0xdcbaef9347856021 0x2145063 (by decide +kernel)
theorem n06473 : Solved ⟨8,0x504841300c2a1907,1,0x1000000000000000000000000⟩ :=
  fork (s:=⟨8,0x504841300c2a1907,1,0x1000000000000000000000000⟩) (includeChild 96 n06474 (noneLeft _)) (by decide +kernel)
theorem n06475 : Solved ⟨8,0x604841300c2a1907,1,0x0⟩ :=
  fork (s:=⟨8,0x604841300c2a1907,1,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n06472 : Solved ⟨7,0x4841300c2a1907,2,0x1000100000000000000000000⟩ :=
  fork (s:=⟨7,0x4841300c2a1907,2,0x1000100000000000000000000⟩) (includeChild 80 n06473 (includeChild 96 n06475 (noneLeft _))) (by decide +kernel)
theorem n06477 : Solved ⟨8,0x605041300c2a1907,1,0x0⟩ :=
  fork (s:=⟨8,0x605041300c2a1907,1,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n06476 : Solved ⟨7,0x5041300c2a1907,2,0x1000000000000000000000000⟩ :=
  fork (s:=⟨7,0x5041300c2a1907,2,0x1000000000000000000000000⟩) (includeChild 96 n06477 (noneLeft _)) (by decide +kernel)
theorem n06478 : Solved ⟨7,0x6041300c2a1907,2,0x0⟩ :=
  fork (s:=⟨7,0x6041300c2a1907,2,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n06453 : Solved ⟨6,0x41300c2a1907,3,0x1000101140000000000000000⟩ :=
  fork (s:=⟨6,0x41300c2a1907,3,0x1000101140000000000000000⟩) (includeChild 66 n06454 (includeChild 68 n06465 (includeChild 72 n06472 (includeChild 80 n06476 (includeChild 96 n06478 (noneLeft _)))))) (by decide +kernel)
theorem n06479 : Solved ⟨6,0x42300c2a1907,3,0x1000101100000000000000000⟩ :=
  smaller 0x543120 0x6453201 5 (by decide +kernel)
theorem n06483 : Solved ⟨9,0x60504844300c2a1907,0,0x0⟩ :=
  identify 1075 0xcba9efd478536021 0x1045263 (by decide +kernel)
theorem n06482 : Solved ⟨8,0x504844300c2a1907,1,0x1000000000000000000000000⟩ :=
  fork (s:=⟨8,0x504844300c2a1907,1,0x1000000000000000000000000⟩) (includeChild 96 n06483 (noneLeft _)) (by decide +kernel)
theorem n06484 : Solved ⟨8,0x604844300c2a1907,1,0x0⟩ :=
  smaller 0x76543120 0x6453201 7 (by decide +kernel)
theorem n06481 : Solved ⟨7,0x4844300c2a1907,2,0x1000100000000000000000000⟩ :=
  fork (s:=⟨7,0x4844300c2a1907,2,0x1000100000000000000000000⟩) (includeChild 80 n06482 (includeChild 96 n06484 (noneLeft _))) (by decide +kernel)
theorem n06486 : Solved ⟨8,0x605044300c2a1907,1,0x0⟩ :=
  fork (s:=⟨8,0x605044300c2a1907,1,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n06485 : Solved ⟨7,0x5044300c2a1907,2,0x1000000000000000000000000⟩ :=
  fork (s:=⟨7,0x5044300c2a1907,2,0x1000000000000000000000000⟩) (includeChild 96 n06486 (noneLeft _)) (by decide +kernel)
theorem n06487 : Solved ⟨7,0x6044300c2a1907,2,0x0⟩ :=
  smaller 0x6543120 0x6453201 6 (by decide +kernel)
theorem n06480 : Solved ⟨6,0x44300c2a1907,3,0x1000101000000000000000000⟩ :=
  fork (s:=⟨6,0x44300c2a1907,3,0x1000101000000000000000000⟩) (includeChild 72 n06481 (includeChild 80 n06485 (includeChild 96 n06487 (noneLeft _)))) (by decide +kernel)
theorem n06490 : Solved ⟨8,0x605048300c2a1907,1,0x0⟩ :=
  fork (s:=⟨8,0x605048300c2a1907,1,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n06489 : Solved ⟨7,0x5048300c2a1907,2,0x1000000000000000000000000⟩ :=
  fork (s:=⟨7,0x5048300c2a1907,2,0x1000000000000000000000000⟩) (includeChild 96 n06490 (noneLeft _)) (by decide +kernel)
theorem n06491 : Solved ⟨7,0x6048300c2a1907,2,0x0⟩ :=
  smaller 0x6543120 0x6453201 6 (by decide +kernel)
theorem n06488 : Solved ⟨6,0x48300c2a1907,3,0x1000100000000000000000000⟩ :=
  fork (s:=⟨6,0x48300c2a1907,3,0x1000100000000000000000000⟩) (includeChild 80 n06489 (includeChild 96 n06491 (noneLeft _))) (by decide +kernel)
theorem n06493 : Solved ⟨7,0x6050300c2a1907,2,0x0⟩ :=
  fork (s:=⟨7,0x6050300c2a1907,2,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n06492 : Solved ⟨6,0x50300c2a1907,3,0x1000000000000000000000000⟩ :=
  fork (s:=⟨6,0x50300c2a1907,3,0x1000000000000000000000000⟩) (includeChild 96 n06493 (noneLeft _)) (by decide +kernel)
theorem n06494 : Solved ⟨6,0x60300c2a1907,3,0x0⟩ :=
  smaller 0x543120 0x6453201 5 (by decide +kernel)
theorem n06452 : Solved ⟨5,0x300c2a1907,4,0x1000101160000000000000000⟩ :=
  fork (s:=⟨5,0x300c2a1907,4,0x1000101160000000000000000⟩) (includeChild 65 n06453 (includeChild 66 n06479 (includeChild 68 n06480 (includeChild 72 n06488 (includeChild 80 n06492 (includeChild 96 n06494 (noneLeft _))))))) (by decide +kernel)
theorem n06499 : Solved ⟨9,0x50484442410c2a1907,0,0x1000000000000000000000000⟩ :=
  overfull 6 (by decide +kernel)
theorem n06500 : Solved ⟨9,0x60484442410c2a1907,0,0x0⟩ :=
  overfull 6 (by decide +kernel)
theorem n06498 : Solved ⟨8,0x484442410c2a1907,1,0x1000100000000000000000000⟩ :=
  fork (s:=⟨8,0x484442410c2a1907,1,0x1000100000000000000000000⟩) (includeChild 80 n06499 (includeChild 96 n06500 (noneLeft _))) (by decide +kernel)
theorem n06502 : Solved ⟨9,0x60504442410c2a1907,0,0x0⟩ :=
  overfull 6 (by decide +kernel)
theorem n06501 : Solved ⟨8,0x504442410c2a1907,1,0x1000000000000000000000000⟩ :=
  fork (s:=⟨8,0x504442410c2a1907,1,0x1000000000000000000000000⟩) (includeChild 96 n06502 (noneLeft _)) (by decide +kernel)
theorem n06503 : Solved ⟨8,0x604442410c2a1907,1,0x0⟩ :=
  smaller 0x76453120 0x6453201 7 (by decide +kernel)
theorem n06497 : Solved ⟨7,0x4442410c2a1907,2,0x1000101000000000000000000⟩ :=
  fork (s:=⟨7,0x4442410c2a1907,2,0x1000101000000000000000000⟩) (includeChild 72 n06498 (includeChild 80 n06501 (includeChild 96 n06503 (noneLeft _)))) (by decide +kernel)
theorem n06506 : Solved ⟨9,0x60504842410c2a1907,0,0x0⟩ :=
  overfull 6 (by decide +kernel)
theorem n06505 : Solved ⟨8,0x504842410c2a1907,1,0x1000000000000000000000000⟩ :=
  fork (s:=⟨8,0x504842410c2a1907,1,0x1000000000000000000000000⟩) (includeChild 96 n06506 (noneLeft _)) (by decide +kernel)
theorem n06507 : Solved ⟨8,0x604842410c2a1907,1,0x0⟩ :=
  smaller 0x76453120 0x6453201 7 (by decide +kernel)
theorem n06504 : Solved ⟨7,0x4842410c2a1907,2,0x1000100000000000000000000⟩ :=
  fork (s:=⟨7,0x4842410c2a1907,2,0x1000100000000000000000000⟩) (includeChild 80 n06505 (includeChild 96 n06507 (noneLeft _))) (by decide +kernel)
theorem n06509 : Solved ⟨8,0x605042410c2a1907,1,0x0⟩ :=
  fork (s:=⟨8,0x605042410c2a1907,1,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n06508 : Solved ⟨7,0x5042410c2a1907,2,0x1000000000000000000000000⟩ :=
  fork (s:=⟨7,0x5042410c2a1907,2,0x1000000000000000000000000⟩) (includeChild 96 n06509 (noneLeft _)) (by decide +kernel)
theorem n06510 : Solved ⟨7,0x6042410c2a1907,2,0x0⟩ :=
  smaller 0x6453120 0x6453201 6 (by decide +kernel)
theorem n06496 : Solved ⟨6,0x42410c2a1907,3,0x1000101100000000000000000⟩ :=
  fork (s:=⟨6,0x42410c2a1907,3,0x1000101100000000000000000⟩) (includeChild 68 n06497 (includeChild 72 n06504 (includeChild 80 n06508 (includeChild 96 n06510 (noneLeft _))))) (by decide +kernel)
theorem n06514 : Solved ⟨9,0x60504844410c2a1907,0,0x0⟩ :=
  overfull 6 (by decide +kernel)
theorem n06513 : Solved ⟨8,0x504844410c2a1907,1,0x1000000000000000000000000⟩ :=
  fork (s:=⟨8,0x504844410c2a1907,1,0x1000000000000000000000000⟩) (includeChild 96 n06514 (noneLeft _)) (by decide +kernel)
theorem n06515 : Solved ⟨8,0x604844410c2a1907,1,0x0⟩ :=
  fork (s:=⟨8,0x604844410c2a1907,1,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n06512 : Solved ⟨7,0x4844410c2a1907,2,0x1000100000000000000000000⟩ :=
  fork (s:=⟨7,0x4844410c2a1907,2,0x1000100000000000000000000⟩) (includeChild 80 n06513 (includeChild 96 n06515 (noneLeft _))) (by decide +kernel)
theorem n06517 : Solved ⟨8,0x605044410c2a1907,1,0x0⟩ :=
  fork (s:=⟨8,0x605044410c2a1907,1,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n06516 : Solved ⟨7,0x5044410c2a1907,2,0x1000000000000000000000000⟩ :=
  fork (s:=⟨7,0x5044410c2a1907,2,0x1000000000000000000000000⟩) (includeChild 96 n06517 (noneLeft _)) (by decide +kernel)
theorem n06518 : Solved ⟨7,0x6044410c2a1907,2,0x0⟩ :=
  fork (s:=⟨7,0x6044410c2a1907,2,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n06511 : Solved ⟨6,0x44410c2a1907,3,0x1000101000000000000000000⟩ :=
  fork (s:=⟨6,0x44410c2a1907,3,0x1000101000000000000000000⟩) (includeChild 72 n06512 (includeChild 80 n06516 (includeChild 96 n06518 (noneLeft _)))) (by decide +kernel)
theorem n06521 : Solved ⟨8,0x605048410c2a1907,1,0x0⟩ :=
  fork (s:=⟨8,0x605048410c2a1907,1,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n06520 : Solved ⟨7,0x5048410c2a1907,2,0x1000000000000000000000000⟩ :=
  fork (s:=⟨7,0x5048410c2a1907,2,0x1000000000000000000000000⟩) (includeChild 96 n06521 (noneLeft _)) (by decide +kernel)
theorem n06522 : Solved ⟨7,0x6048410c2a1907,2,0x0⟩ :=
  fork (s:=⟨7,0x6048410c2a1907,2,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n06519 : Solved ⟨6,0x48410c2a1907,3,0x1000100000000000000000000⟩ :=
  fork (s:=⟨6,0x48410c2a1907,3,0x1000100000000000000000000⟩) (includeChild 80 n06520 (includeChild 96 n06522 (noneLeft _))) (by decide +kernel)
theorem n06524 : Solved ⟨7,0x6050410c2a1907,2,0x0⟩ :=
  fork (s:=⟨7,0x6050410c2a1907,2,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n06523 : Solved ⟨6,0x50410c2a1907,3,0x1000000000000000000000000⟩ :=
  fork (s:=⟨6,0x50410c2a1907,3,0x1000000000000000000000000⟩) (includeChild 96 n06524 (noneLeft _)) (by decide +kernel)
theorem n06525 : Solved ⟨6,0x60410c2a1907,3,0x0⟩ :=
  fork (s:=⟨6,0x60410c2a1907,3,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n06495 : Solved ⟨5,0x410c2a1907,4,0x1000101140000000000000000⟩ :=
  fork (s:=⟨5,0x410c2a1907,4,0x1000101140000000000000000⟩) (includeChild 66 n06496 (includeChild 68 n06511 (includeChild 72 n06519 (includeChild 80 n06523 (includeChild 96 n06525 (noneLeft _)))))) (by decide +kernel)
theorem n06526 : Solved ⟨5,0x420c2a1907,4,0x1000101100000000000000000⟩ :=
  smaller 0x43120 0x6453201 4 (by decide +kernel)
theorem n06530 : Solved ⟨8,0x605048440c2a1907,1,0x0⟩ :=
  fork (s:=⟨8,0x605048440c2a1907,1,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n06529 : Solved ⟨7,0x5048440c2a1907,2,0x1000000000000000000000000⟩ :=
  fork (s:=⟨7,0x5048440c2a1907,2,0x1000000000000000000000000⟩) (includeChild 96 n06530 (noneLeft _)) (by decide +kernel)
theorem n06531 : Solved ⟨7,0x6048440c2a1907,2,0x0⟩ :=
  smaller 0x6543120 0x6453201 6 (by decide +kernel)
theorem n06528 : Solved ⟨6,0x48440c2a1907,3,0x1000100000000000000000000⟩ :=
  fork (s:=⟨6,0x48440c2a1907,3,0x1000100000000000000000000⟩) (includeChild 80 n06529 (includeChild 96 n06531 (noneLeft _))) (by decide +kernel)
theorem n06533 : Solved ⟨7,0x6050440c2a1907,2,0x0⟩ :=
  fork (s:=⟨7,0x6050440c2a1907,2,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n06532 : Solved ⟨6,0x50440c2a1907,3,0x1000000000000000000000000⟩ :=
  fork (s:=⟨6,0x50440c2a1907,3,0x1000000000000000000000000⟩) (includeChild 96 n06533 (noneLeft _)) (by decide +kernel)
theorem n06534 : Solved ⟨6,0x60440c2a1907,3,0x0⟩ :=
  smaller 0x543120 0x6453201 5 (by decide +kernel)
theorem n06527 : Solved ⟨5,0x440c2a1907,4,0x1000101000000000000000000⟩ :=
  fork (s:=⟨5,0x440c2a1907,4,0x1000101000000000000000000⟩) (includeChild 72 n06528 (includeChild 80 n06532 (includeChild 96 n06534 (noneLeft _)))) (by decide +kernel)
theorem n06537 : Solved ⟨7,0x6050480c2a1907,2,0x0⟩ :=
  fork (s:=⟨7,0x6050480c2a1907,2,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n06536 : Solved ⟨6,0x50480c2a1907,3,0x1000000000000000000000000⟩ :=
  fork (s:=⟨6,0x50480c2a1907,3,0x1000000000000000000000000⟩) (includeChild 96 n06537 (noneLeft _)) (by decide +kernel)
theorem n06538 : Solved ⟨6,0x60480c2a1907,3,0x0⟩ :=
  smaller 0x543120 0x6453201 5 (by decide +kernel)
theorem n06535 : Solved ⟨5,0x480c2a1907,4,0x1000100000000000000000000⟩ :=
  fork (s:=⟨5,0x480c2a1907,4,0x1000100000000000000000000⟩) (includeChild 80 n06536 (includeChild 96 n06538 (noneLeft _))) (by decide +kernel)
theorem n06540 : Solved ⟨6,0x60500c2a1907,3,0x0⟩ :=
  fork (s:=⟨6,0x60500c2a1907,3,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n06539 : Solved ⟨5,0x500c2a1907,4,0x1000000000000000000000000⟩ :=
  fork (s:=⟨5,0x500c2a1907,4,0x1000000000000000000000000⟩) (includeChild 96 n06540 (noneLeft _)) (by decide +kernel)
theorem n06541 : Solved ⟨5,0x600c2a1907,4,0x0⟩ :=
  smaller 0x43120 0x6453201 4 (by decide +kernel)
theorem n06542 : Solved ⟨4,0x122a1907,5,0x1000101160001001200100000⟩ :=
  smaller 0x3201 0x6521430 3 (by decide +kernel)
theorem n06544 : Solved ⟨5,0x21142a1907,4,0x1000101160001001000000000⟩ :=
  smaller 0x34120 0x6453201 3 (by decide +kernel)
theorem n06549 : Solved ⟨9,0x4442413024142a1907,0,0x1000101000000000000000000⟩ :=
  identify 918 0xcbfdea9768534120 0x3645102 (by decide +kernel)
theorem n06550 : Solved ⟨9,0x4842413024142a1907,0,0x1000100000000000000000000⟩ :=
  identify 313 0xfbdeca9876345012 0x6245310 (by decide +kernel)
theorem n06551 : Solved ⟨9,0x5042413024142a1907,0,0x1000000000000000000000000⟩ :=
  identify 756 0xdcfb9ea678435120 0x3620514 (by decide +kernel)
theorem n06552 : Solved ⟨9,0x6042413024142a1907,0,0x0⟩ :=
  smaller 0x867534120 0x6453201 8 (by decide +kernel)
theorem n06548 : Solved ⟨8,0x42413024142a1907,1,0x1000101100000000000000000⟩ :=
  fork (s:=⟨8,0x42413024142a1907,1,0x1000101100000000000000000⟩) (includeChild 68 n06549 (includeChild 72 n06550 (includeChild 80 n06551 (includeChild 96 n06552 (noneLeft _))))) (by decide +kernel)
theorem n06554 : Solved ⟨9,0x4844413024142a1907,0,0x1000100000000000000000000⟩ :=
  smaller 0x786453201 0x6521430 7 (by decide +kernel)
theorem n06555 : Solved ⟨9,0x5044413024142a1907,0,0x1000000000000000000000000⟩ :=
  identify 1074 0xdcbaf9e678453210 0x3160524 (by decide +kernel)
theorem n06556 : Solved ⟨9,0x6044413024142a1907,0,0x0⟩ :=
  identify 1028 0xbadcfe9678354201 0x1364025 (by decide +kernel)
theorem n06553 : Solved ⟨8,0x44413024142a1907,1,0x1000101000000000000000000⟩ :=
  fork (s:=⟨8,0x44413024142a1907,1,0x1000101000000000000000000⟩) (includeChild 72 n06554 (includeChild 80 n06555 (includeChild 96 n06556 (noneLeft _)))) (by decide +kernel)
theorem n06557 : Solved ⟨8,0x48413024142a1907,1,0x1000100000000000000000000⟩ :=
  smaller 0x76453201 0x6521430 7 (by decide +kernel)
theorem n06558 : Solved ⟨8,0x50413024142a1907,1,0x1000000000000000000000000⟩ :=
  smaller 0x76453201 0x6521430 7 (by decide +kernel)
theorem n06559 : Solved ⟨8,0x60413024142a1907,1,0x0⟩ :=
  fork (s:=⟨8,0x60413024142a1907,1,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n06547 : Solved ⟨7,0x413024142a1907,2,0x1000101140000000000000000⟩ :=
  fork (s:=⟨7,0x413024142a1907,2,0x1000101140000000000000000⟩) (includeChild 66 n06548 (includeChild 68 n06553 (includeChild 72 n06557 (includeChild 80 n06558 (includeChild 96 n06559 (noneLeft _)))))) (by decide +kernel)
theorem n06560 : Solved ⟨7,0x423024142a1907,2,0x1000101100000000000000000⟩ :=
  smaller 0x6534120 0x6453201 6 (by decide +kernel)
theorem n06562 : Solved ⟨8,0x48443024142a1907,1,0x1000100000000000000000000⟩ :=
  smaller 0x67453201 0x6521430 6 (by decide +kernel)
theorem n06564 : Solved ⟨9,0x6050443024142a1907,0,0x0⟩ :=
  identify 1037 0xedcba9f678345210 0x3106245 (by decide +kernel)
theorem n06563 : Solved ⟨8,0x50443024142a1907,1,0x1000000000000000000000000⟩ :=
  fork (s:=⟨8,0x50443024142a1907,1,0x1000000000000000000000000⟩) (includeChild 96 n06564 (noneLeft _)) (by decide +kernel)
theorem n06565 : Solved ⟨8,0x60443024142a1907,1,0x0⟩ :=
  smaller 0x76534120 0x6453201 7 (by decide +kernel)
theorem n06561 : Solved ⟨7,0x443024142a1907,2,0x1000101000000000000000000⟩ :=
  fork (s:=⟨7,0x443024142a1907,2,0x1000101000000000000000000⟩) (includeChild 72 n06562 (includeChild 80 n06563 (includeChild 96 n06565 (noneLeft _)))) (by decide +kernel)
theorem n06566 : Solved ⟨7,0x483024142a1907,2,0x1000100000000000000000000⟩ :=
  smaller 0x6453201 0x6521430 6 (by decide +kernel)
theorem n06567 : Solved ⟨7,0x503024142a1907,2,0x1000000000000000000000000⟩ :=
  smaller 0x6453201 0x6521430 6 (by decide +kernel)
theorem n06568 : Solved ⟨7,0x603024142a1907,2,0x0⟩ :=
  smaller 0x6534120 0x6453201 6 (by decide +kernel)
theorem n06546 : Solved ⟨6,0x3024142a1907,3,0x1000101160000000000000000⟩ :=
  fork (s:=⟨6,0x3024142a1907,3,0x1000101160000000000000000⟩) (includeChild 65 n06547 (includeChild 66 n06560 (includeChild 68 n06561 (includeChild 72 n06566 (includeChild 80 n06567 (includeChild 96 n06568 (noneLeft _))))))) (by decide +kernel)
theorem n06572 : Solved ⟨9,0x4844424124142a1907,0,0x1000100000000000000000000⟩ :=
  identify 829 0xdcfea9b346587120 0x4510362 (by decide +kernel)
theorem n06573 : Solved ⟨9,0x5044424124142a1907,0,0x1000000000000000000000000⟩ :=
  identify 1071 0xfecbd9a483567210 0x5340162 (by decide +kernel)
theorem n06574 : Solved ⟨9,0x6044424124142a1907,0,0x0⟩ :=
  smaller 0x875634120 0x6453201 8 (by decide +kernel)
theorem n06571 : Solved ⟨8,0x44424124142a1907,1,0x1000101000000000000000000⟩ :=
  fork (s:=⟨8,0x44424124142a1907,1,0x1000101000000000000000000⟩) (includeChild 72 n06572 (includeChild 80 n06573 (includeChild 96 n06574 (noneLeft _)))) (by decide +kernel)
theorem n06576 : Solved ⟨9,0x5048424124142a1907,0,0x1000000000000000000000000⟩ :=
  identify 673 0xfed9bac438567210 0x5402136 (by decide +kernel)
theorem n06577 : Solved ⟨9,0x6048424124142a1907,0,0x0⟩ :=
  smaller 0x875634120 0x6453201 8 (by decide +kernel)
theorem n06575 : Solved ⟨8,0x48424124142a1907,1,0x1000100000000000000000000⟩ :=
  fork (s:=⟨8,0x48424124142a1907,1,0x1000100000000000000000000⟩) (includeChild 80 n06576 (includeChild 96 n06577 (noneLeft _))) (by decide +kernel)
theorem n06579 : Solved ⟨9,0x6050424124142a1907,0,0x0⟩ :=
  identify 923 0xdcbefa9347865120 0x3245106 (by decide +kernel)
theorem n06578 : Solved ⟨8,0x50424124142a1907,1,0x1000000000000000000000000⟩ :=
  fork (s:=⟨8,0x50424124142a1907,1,0x1000000000000000000000000⟩) (includeChild 96 n06579 (noneLeft _)) (by decide +kernel)
theorem n06580 : Solved ⟨8,0x60424124142a1907,1,0x0⟩ :=
  smaller 0x75634120 0x6453201 7 (by decide +kernel)
theorem n06570 : Solved ⟨7,0x424124142a1907,2,0x1000101100000000000000000⟩ :=
  fork (s:=⟨7,0x424124142a1907,2,0x1000101100000000000000000⟩) (includeChild 68 n06571 (includeChild 72 n06575 (includeChild 80 n06578 (includeChild 96 n06580 (noneLeft _))))) (by decide +kernel)
theorem n06583 : Solved ⟨9,0x5048444124142a1907,0,0x1000000000000000000000000⟩ :=
  identify 1067 0xfebad9c483576201 0x5140362 (by decide +kernel)
theorem n06584 : Solved ⟨9,0x6048444124142a1907,0,0x0⟩ :=
  identify 837 0xedbaf9c384576120 0x4150362 (by decide +kernel)
theorem n06582 : Solved ⟨8,0x48444124142a1907,1,0x1000100000000000000000000⟩ :=
  fork (s:=⟨8,0x48444124142a1907,1,0x1000100000000000000000000⟩) (includeChild 80 n06583 (includeChild 96 n06584 (noneLeft _))) (by decide +kernel)
theorem n06586 : Solved ⟨9,0x6050444124142a1907,0,0x0⟩ :=
  identify 1077 0xbadce9f735846201 0x1340562 (by decide +kernel)
theorem n06585 : Solved ⟨8,0x50444124142a1907,1,0x1000000000000000000000000⟩ :=
  fork (s:=⟨8,0x50444124142a1907,1,0x1000000000000000000000000⟩) (includeChild 96 n06586 (noneLeft _)) (by decide +kernel)
theorem n06587 : Solved ⟨8,0x60444124142a1907,1,0x0⟩ :=
  fork (s:=⟨8,0x60444124142a1907,1,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n06581 : Solved ⟨7,0x444124142a1907,2,0x1000101000000000000000000⟩ :=
  fork (s:=⟨7,0x444124142a1907,2,0x1000101000000000000000000⟩) (includeChild 72 n06582 (includeChild 80 n06585 (includeChild 96 n06587 (noneLeft _)))) (by decide +kernel)
theorem n06590 : Solved ⟨9,0x6050484124142a1907,0,0x0⟩ :=
  identify 922 0xbaefc9d374856201 0x1452036 (by decide +kernel)
theorem n06589 : Solved ⟨8,0x50484124142a1907,1,0x1000000000000000000000000⟩ :=
  fork (s:=⟨8,0x50484124142a1907,1,0x1000000000000000000000000⟩) (includeChild 96 n06590 (noneLeft _)) (by decide +kernel)
theorem n06591 : Solved ⟨8,0x60484124142a1907,1,0x0⟩ :=
  fork (s:=⟨8,0x60484124142a1907,1,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n06588 : Solved ⟨7,0x484124142a1907,2,0x1000100000000000000000000⟩ :=
  fork (s:=⟨7,0x484124142a1907,2,0x1000100000000000000000000⟩) (includeChild 80 n06589 (includeChild 96 n06591 (noneLeft _))) (by decide +kernel)
theorem n06593 : Solved ⟨8,0x60504124142a1907,1,0x0⟩ :=
  fork (s:=⟨8,0x60504124142a1907,1,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n06592 : Solved ⟨7,0x504124142a1907,2,0x1000000000000000000000000⟩ :=
  fork (s:=⟨7,0x504124142a1907,2,0x1000000000000000000000000⟩) (includeChild 96 n06593 (noneLeft _)) (by decide +kernel)
theorem n06594 : Solved ⟨7,0x604124142a1907,2,0x0⟩ :=
  fork (s:=⟨7,0x604124142a1907,2,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n06569 : Solved ⟨6,0x4124142a1907,3,0x1000101140000000000000000⟩ :=
  fork (s:=⟨6,0x4124142a1907,3,0x1000101140000000000000000⟩) (includeChild 66 n06570 (includeChild 68 n06581 (includeChild 72 n06588 (includeChild 80 n06592 (includeChild 96 n06594 (noneLeft _)))))) (by decide +kernel)
theorem n06595 : Solved ⟨6,0x4224142a1907,3,0x1000101100000000000000000⟩ :=
  smaller 0x534120 0x6453201 5 (by decide +kernel)
theorem n06599 : Solved ⟨9,0x6050484424142a1907,0,0x0⟩ :=
  identify 1036 0xcba9efd738465021 0x1045362 (by decide +kernel)
theorem n06598 : Solved ⟨8,0x50484424142a1907,1,0x1000000000000000000000000⟩ :=
  fork (s:=⟨8,0x50484424142a1907,1,0x1000000000000000000000000⟩) (includeChild 96 n06599 (noneLeft _)) (by decide +kernel)
theorem n06600 : Solved ⟨8,0x60484424142a1907,1,0x0⟩ :=
  smaller 0x76534120 0x6453201 7 (by decide +kernel)
theorem n06597 : Solved ⟨7,0x484424142a1907,2,0x1000100000000000000000000⟩ :=
  fork (s:=⟨7,0x484424142a1907,2,0x1000100000000000000000000⟩) (includeChild 80 n06598 (includeChild 96 n06600 (noneLeft _))) (by decide +kernel)
theorem n06602 : Solved ⟨8,0x60504424142a1907,1,0x0⟩ :=
  fork (s:=⟨8,0x60504424142a1907,1,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n06601 : Solved ⟨7,0x504424142a1907,2,0x1000000000000000000000000⟩ :=
  fork (s:=⟨7,0x504424142a1907,2,0x1000000000000000000000000⟩) (includeChild 96 n06602 (noneLeft _)) (by decide +kernel)
theorem n06603 : Solved ⟨7,0x604424142a1907,2,0x0⟩ :=
  smaller 0x6534120 0x6453201 6 (by decide +kernel)
theorem n06596 : Solved ⟨6,0x4424142a1907,3,0x1000101000000000000000000⟩ :=
  fork (s:=⟨6,0x4424142a1907,3,0x1000101000000000000000000⟩) (includeChild 72 n06597 (includeChild 80 n06601 (includeChild 96 n06603 (noneLeft _)))) (by decide +kernel)
theorem n06606 : Solved ⟨8,0x60504824142a1907,1,0x0⟩ :=
  fork (s:=⟨8,0x60504824142a1907,1,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n06605 : Solved ⟨7,0x504824142a1907,2,0x1000000000000000000000000⟩ :=
  fork (s:=⟨7,0x504824142a1907,2,0x1000000000000000000000000⟩) (includeChild 96 n06606 (noneLeft _)) (by decide +kernel)
theorem n06607 : Solved ⟨7,0x604824142a1907,2,0x0⟩ :=
  smaller 0x6534120 0x6453201 6 (by decide +kernel)
theorem n06604 : Solved ⟨6,0x4824142a1907,3,0x1000100000000000000000000⟩ :=
  fork (s:=⟨6,0x4824142a1907,3,0x1000100000000000000000000⟩) (includeChild 80 n06605 (includeChild 96 n06607 (noneLeft _))) (by decide +kernel)
theorem n06609 : Solved ⟨7,0x605024142a1907,2,0x0⟩ :=
  fork (s:=⟨7,0x605024142a1907,2,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n06608 : Solved ⟨6,0x5024142a1907,3,0x1000000000000000000000000⟩ :=
  fork (s:=⟨6,0x5024142a1907,3,0x1000000000000000000000000⟩) (includeChild 96 n06609 (noneLeft _)) (by decide +kernel)
theorem n06610 : Solved ⟨6,0x6024142a1907,3,0x0⟩ :=
  smaller 0x534120 0x6453201 5 (by decide +kernel)
theorem n06545 : Solved ⟨5,0x24142a1907,4,0x1000101160001000000000000⟩ :=
  fork (s:=⟨5,0x24142a1907,4,0x1000101160001000000000000⟩) (includeChild 48 n06546 (includeChild 65 n06569 (includeChild 66 n06595 (includeChild 68 n06596 (includeChild 72 n06604 (includeChild 80 n06608 (includeChild 96 n06610 (noneLeft _)))))))) (by decide +kernel)
theorem n06611 : Solved ⟨5,0x30142a1907,4,0x1000101160000000000000000⟩ :=
  smaller 0x43201 0x6521430 4 (by decide +kernel)
theorem n06616 : Solved ⟨9,0x5048444241142a1907,0,0x1000000000000000000000000⟩ :=
  overfull 6 (by decide +kernel)
theorem n06617 : Solved ⟨9,0x6048444241142a1907,0,0x0⟩ :=
  overfull 6 (by decide +kernel)
theorem n06615 : Solved ⟨8,0x48444241142a1907,1,0x1000100000000000000000000⟩ :=
  fork (s:=⟨8,0x48444241142a1907,1,0x1000100000000000000000000⟩) (includeChild 80 n06616 (includeChild 96 n06617 (noneLeft _))) (by decide +kernel)
theorem n06619 : Solved ⟨9,0x6050444241142a1907,0,0x0⟩ :=
  overfull 6 (by decide +kernel)
theorem n06618 : Solved ⟨8,0x50444241142a1907,1,0x1000000000000000000000000⟩ :=
  fork (s:=⟨8,0x50444241142a1907,1,0x1000000000000000000000000⟩) (includeChild 96 n06619 (noneLeft _)) (by decide +kernel)
theorem n06620 : Solved ⟨8,0x60444241142a1907,1,0x0⟩ :=
  fork (s:=⟨8,0x60444241142a1907,1,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n06614 : Solved ⟨7,0x444241142a1907,2,0x1000101000000000000000000⟩ :=
  fork (s:=⟨7,0x444241142a1907,2,0x1000101000000000000000000⟩) (includeChild 72 n06615 (includeChild 80 n06618 (includeChild 96 n06620 (noneLeft _)))) (by decide +kernel)
theorem n06622 : Solved ⟨8,0x50484241142a1907,1,0x1000000000000000000000000⟩ :=
  smaller 0x57643201 0x6521430 6 (by decide +kernel)
theorem n06623 : Solved ⟨8,0x60484241142a1907,1,0x0⟩ :=
  fork (s:=⟨8,0x60484241142a1907,1,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n06621 : Solved ⟨7,0x484241142a1907,2,0x1000100000000000000000000⟩ :=
  fork (s:=⟨7,0x484241142a1907,2,0x1000100000000000000000000⟩) (includeChild 80 n06622 (includeChild 96 n06623 (noneLeft _))) (by decide +kernel)
theorem n06625 : Solved ⟨8,0x60504241142a1907,1,0x0⟩ :=
  fork (s:=⟨8,0x60504241142a1907,1,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n06624 : Solved ⟨7,0x504241142a1907,2,0x1000000000000000000000000⟩ :=
  fork (s:=⟨7,0x504241142a1907,2,0x1000000000000000000000000⟩) (includeChild 96 n06625 (noneLeft _)) (by decide +kernel)
theorem n06626 : Solved ⟨7,0x604241142a1907,2,0x0⟩ :=
  fork (s:=⟨7,0x604241142a1907,2,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n06613 : Solved ⟨6,0x4241142a1907,3,0x1000101100000000000000000⟩ :=
  fork (s:=⟨6,0x4241142a1907,3,0x1000101100000000000000000⟩) (includeChild 68 n06614 (includeChild 72 n06621 (includeChild 80 n06624 (includeChild 96 n06626 (noneLeft _))))) (by decide +kernel)
theorem n06628 : Solved ⟨7,0x484441142a1907,2,0x1000100000000000000000000⟩ :=
  smaller 0x5643201 0x6521430 5 (by decide +kernel)
theorem n06630 : Solved ⟨8,0x60504441142a1907,1,0x0⟩ :=
  fork (s:=⟨8,0x60504441142a1907,1,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n06629 : Solved ⟨7,0x504441142a1907,2,0x1000000000000000000000000⟩ :=
  fork (s:=⟨7,0x504441142a1907,2,0x1000000000000000000000000⟩) (includeChild 96 n06630 (noneLeft _)) (by decide +kernel)
theorem n06631 : Solved ⟨7,0x604441142a1907,2,0x0⟩ :=
  fork (s:=⟨7,0x604441142a1907,2,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n06627 : Solved ⟨6,0x4441142a1907,3,0x1000101000000000000000000⟩ :=
  fork (s:=⟨6,0x4441142a1907,3,0x1000101000000000000000000⟩) (includeChild 72 n06628 (includeChild 80 n06629 (includeChild 96 n06631 (noneLeft _)))) (by decide +kernel)
theorem n06632 : Solved ⟨6,0x4841142a1907,3,0x1000100000000000000000000⟩ :=
  smaller 0x543201 0x6521430 5 (by decide +kernel)
theorem n06633 : Solved ⟨6,0x5041142a1907,3,0x1000000000000000000000000⟩ :=
  smaller 0x543201 0x6521430 5 (by decide +kernel)
theorem n06634 : Solved ⟨6,0x6041142a1907,3,0x0⟩ :=
  fork (s:=⟨6,0x6041142a1907,3,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n06612 : Solved ⟨5,0x41142a1907,4,0x1000101140000000000000000⟩ :=
  fork (s:=⟨5,0x41142a1907,4,0x1000101140000000000000000⟩) (includeChild 66 n06613 (includeChild 68 n06627 (includeChild 72 n06632 (includeChild 80 n06633 (includeChild 96 n06634 (noneLeft _)))))) (by decide +kernel)
theorem n06639 : Solved ⟨9,0x6050484442142a1907,0,0x0⟩ :=
  overfull 6 (by decide +kernel)
theorem n06638 : Solved ⟨8,0x50484442142a1907,1,0x1000000000000000000000000⟩ :=
  fork (s:=⟨8,0x50484442142a1907,1,0x1000000000000000000000000⟩) (includeChild 96 n06639 (noneLeft _)) (by decide +kernel)
theorem n06640 : Solved ⟨8,0x60484442142a1907,1,0x0⟩ :=
  fork (s:=⟨8,0x60484442142a1907,1,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n06637 : Solved ⟨7,0x484442142a1907,2,0x1000100000000000000000000⟩ :=
  fork (s:=⟨7,0x484442142a1907,2,0x1000100000000000000000000⟩) (includeChild 80 n06638 (includeChild 96 n06640 (noneLeft _))) (by decide +kernel)
theorem n06642 : Solved ⟨8,0x60504442142a1907,1,0x0⟩ :=
  fork (s:=⟨8,0x60504442142a1907,1,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n06641 : Solved ⟨7,0x504442142a1907,2,0x1000000000000000000000000⟩ :=
  fork (s:=⟨7,0x504442142a1907,2,0x1000000000000000000000000⟩) (includeChild 96 n06642 (noneLeft _)) (by decide +kernel)
theorem n06643 : Solved ⟨7,0x604442142a1907,2,0x0⟩ :=
  fork (s:=⟨7,0x604442142a1907,2,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n06636 : Solved ⟨6,0x4442142a1907,3,0x1000101000000000000000000⟩ :=
  fork (s:=⟨6,0x4442142a1907,3,0x1000101000000000000000000⟩) (includeChild 72 n06637 (includeChild 80 n06641 (includeChild 96 n06643 (noneLeft _)))) (by decide +kernel)
theorem n06645 : Solved ⟨7,0x504842142a1907,2,0x1000000000000000000000000⟩ :=
  smaller 0x4653201 0x6521430 5 (by decide +kernel)
theorem n06646 : Solved ⟨7,0x604842142a1907,2,0x0⟩ :=
  fork (s:=⟨7,0x604842142a1907,2,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n06644 : Solved ⟨6,0x4842142a1907,3,0x1000100000000000000000000⟩ :=
  fork (s:=⟨6,0x4842142a1907,3,0x1000100000000000000000000⟩) (includeChild 80 n06645 (includeChild 96 n06646 (noneLeft _))) (by decide +kernel)
theorem n06648 : Solved ⟨7,0x605042142a1907,2,0x0⟩ :=
  fork (s:=⟨7,0x605042142a1907,2,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n06647 : Solved ⟨6,0x5042142a1907,3,0x1000000000000000000000000⟩ :=
  fork (s:=⟨6,0x5042142a1907,3,0x1000000000000000000000000⟩) (includeChild 96 n06648 (noneLeft _)) (by decide +kernel)
theorem n06649 : Solved ⟨6,0x6042142a1907,3,0x0⟩ :=
  fork (s:=⟨6,0x6042142a1907,3,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n06635 : Solved ⟨5,0x42142a1907,4,0x1000101100000000000000000⟩ :=
  fork (s:=⟨5,0x42142a1907,4,0x1000101100000000000000000⟩) (includeChild 68 n06636 (includeChild 72 n06644 (includeChild 80 n06647 (includeChild 96 n06649 (noneLeft _))))) (by decide +kernel)
theorem n06651 : Solved ⟨6,0x4844142a1907,3,0x1000100000000000000000000⟩ :=
  smaller 0x453201 0x6521430 4 (by decide +kernel)
theorem n06653 : Solved ⟨7,0x605044142a1907,2,0x0⟩ :=
  fork (s:=⟨7,0x605044142a1907,2,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n06652 : Solved ⟨6,0x5044142a1907,3,0x1000000000000000000000000⟩ :=
  fork (s:=⟨6,0x5044142a1907,3,0x1000000000000000000000000⟩) (includeChild 96 n06653 (noneLeft _)) (by decide +kernel)
theorem n06654 : Solved ⟨6,0x6044142a1907,3,0x0⟩ :=
  fork (s:=⟨6,0x6044142a1907,3,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n06650 : Solved ⟨5,0x44142a1907,4,0x1000101000000000000000000⟩ :=
  fork (s:=⟨5,0x44142a1907,4,0x1000101000000000000000000⟩) (includeChild 72 n06651 (includeChild 80 n06652 (includeChild 96 n06654 (noneLeft _)))) (by decide +kernel)
theorem n06655 : Solved ⟨5,0x48142a1907,4,0x1000100000000000000000000⟩ :=
  smaller 0x43201 0x6521430 4 (by decide +kernel)
theorem n06656 : Solved ⟨5,0x50142a1907,4,0x1000000000000000000000000⟩ :=
  smaller 0x43201 0x6521430 4 (by decide +kernel)
theorem n06657 : Solved ⟨5,0x60142a1907,4,0x0⟩ :=
  fork (s:=⟨5,0x60142a1907,4,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n06543 : Solved ⟨4,0x142a1907,5,0x1000101160001001200000000⟩ :=
  fork (s:=⟨4,0x142a1907,5,0x1000101160001001200000000⟩) (includeChild 33 n06544 (includeChild 36 n06545 (includeChild 48 n06611 (includeChild 65 n06612 (includeChild 66 n06635 (includeChild 68 n06650 (includeChild 72 n06655 (includeChild 80 n06656 (includeChild 96 n06657 (noneLeft _)))))))))) (by decide +kernel)
theorem n06658 : Solved ⟨4,0x212a1907,5,0x1000101160001001000000000⟩ :=
  smaller 0x3120 0x6453201 3 (by decide +kernel)
theorem n06659 : Solved ⟨4,0x242a1907,5,0x1000101160001000000000000⟩ :=
  smaller 0x3120 0x6453201 3 (by decide +kernel)
theorem n06660 : Solved ⟨4,0x302a1907,5,0x1000101160000000000000000⟩ :=
  smaller 0x3201 0x6521430 3 (by decide +kernel)
theorem n06665 : Solved ⟨8,0x4121120c342a1907,0,0x1000101140000000000000000⟩ :=
  identify 33 0xfeda9b8c74561230 0x6324150 (by decide +kernel)
theorem n06666 : Solved ⟨8,0x4221120c342a1907,0,0x1000101100000000000000000⟩ :=
  smaller 0x75643120 0x6453201 7 (by decide +kernel)
theorem n06667 : Solved ⟨8,0x4421120c342a1907,0,0x1000101000000000000000000⟩ :=
  smaller 0x76452310 0x6534120 7 (by decide +kernel)
theorem n06668 : Solved ⟨8,0x4821120c342a1907,0,0x1000100000000000000000000⟩ :=
  smaller 0x76453201 0x6521430 7 (by decide +kernel)
theorem n06669 : Solved ⟨8,0x5021120c342a1907,0,0x1000000000000000000000000⟩ :=
  smaller 0x76452310 0x6534120 7 (by decide +kernel)
theorem n06670 : Solved ⟨8,0x6021120c342a1907,0,0x0⟩ :=
  smaller 0x75643120 0x6453201 7 (by decide +kernel)
theorem n06664 : Solved ⟨7,0x21120c342a1907,1,0x1000101160000000000000000⟩ :=
  fork (s:=⟨7,0x21120c342a1907,1,0x1000101160000000000000000⟩) (includeChild 65 n06665 (includeChild 66 n06666 (includeChild 68 n06667 (includeChild 72 n06668 (includeChild 80 n06669 (includeChild 96 n06670 (noneLeft _))))))) (by decide +kernel)
theorem n06672 : Solved ⟨8,0x4241120c342a1907,0,0x1000101100000000000000000⟩ :=
  identify 170 0xfedca9b867452310 0x6532401 (by decide +kernel)
theorem n06673 : Solved ⟨8,0x4441120c342a1907,0,0x1000101000000000000000000⟩ :=
  smaller 0x76452310 0x6534120 7 (by decide +kernel)
theorem n06674 : Solved ⟨8,0x4841120c342a1907,0,0x1000100000000000000000000⟩ :=
  smaller 0x76453201 0x6521430 7 (by decide +kernel)
theorem n06675 : Solved ⟨8,0x5041120c342a1907,0,0x1000000000000000000000000⟩ :=
  smaller 0x76452310 0x6534120 7 (by decide +kernel)
theorem n06676 : Solved ⟨8,0x6041120c342a1907,0,0x0⟩ :=
  identify 155 0xfebac9d876451230 0x6324150 (by decide +kernel)
theorem n06671 : Solved ⟨7,0x41120c342a1907,1,0x1000101140000000000000000⟩ :=
  fork (s:=⟨7,0x41120c342a1907,1,0x1000101140000000000000000⟩) (includeChild 66 n06672 (includeChild 68 n06673 (includeChild 72 n06674 (includeChild 80 n06675 (includeChild 96 n06676 (noneLeft _)))))) (by decide +kernel)
theorem n06678 : Solved ⟨8,0x4442120c342a1907,0,0x1000101000000000000000000⟩ :=
  identify 129 0xfedc98ba67543210 0x6504312 (by decide +kernel)
theorem n06679 : Solved ⟨8,0x4842120c342a1907,0,0x1000100000000000000000000⟩ :=
  smaller 0x76541032 0x6042315 7 (by decide +kernel)
theorem n06680 : Solved ⟨8,0x5042120c342a1907,0,0x1000000000000000000000000⟩ :=
  identify 127 0xfedc98ab67453201 0x6502314 (by decide +kernel)
theorem n06681 : Solved ⟨8,0x6042120c342a1907,0,0x0⟩ :=
  smaller 0x67541032 0x6042315 6 (by decide +kernel)
theorem n06677 : Solved ⟨7,0x42120c342a1907,1,0x1000101100000000000000000⟩ :=
  fork (s:=⟨7,0x42120c342a1907,1,0x1000101100000000000000000⟩) (includeChild 68 n06678 (includeChild 72 n06679 (includeChild 80 n06680 (includeChild 96 n06681 (noneLeft _))))) (by decide +kernel)
theorem n06682 : Solved ⟨7,0x44120c342a1907,1,0x1000101000000000000000000⟩ :=
  smaller 0x6452310 0x6534120 6 (by decide +kernel)
theorem n06683 : Solved ⟨7,0x48120c342a1907,1,0x1000100000000000000000000⟩ :=
  smaller 0x6453201 0x6521430 6 (by decide +kernel)
theorem n06684 : Solved ⟨7,0x50120c342a1907,1,0x1000000000000000000000000⟩ :=
  smaller 0x6452310 0x6534120 6 (by decide +kernel)
theorem n06685 : Solved ⟨7,0x60120c342a1907,1,0x0⟩ :=
  smaller 0x6541032 0x6042315 6 (by decide +kernel)
theorem n06663 : Solved ⟨6,0x120c342a1907,2,0x1000101160000000200000000⟩ :=
  fork (s:=⟨6,0x120c342a1907,2,0x1000101160000000200000000⟩) (includeChild 33 n06664 (includeChild 65 n06671 (includeChild 66 n06677 (includeChild 68 n06682 (includeChild 72 n06683 (includeChild 80 n06684 (includeChild 96 n06685 (noneLeft _)))))))) (by decide +kernel)
theorem n06686 : Solved ⟨6,0x210c342a1907,2,0x1000101160000000000000000⟩ :=
  smaller 0x543120 0x6453201 5 (by decide +kernel)
theorem n06689 : Solved ⟨8,0x4442410c342a1907,0,0x1000101000000000000000000⟩ :=
  identify 1023 0xcbedf98a65743120 0x4561032 (by decide +kernel)
theorem n06690 : Solved ⟨8,0x4842410c342a1907,0,0x1000100000000000000000000⟩ :=
  identify 1041 0xcbedf98a65743120 0x4561023 (by decide +kernel)
theorem n06691 : Solved ⟨8,0x5042410c342a1907,0,0x1000000000000000000000000⟩ :=
  identify 770 0xedf8ab9c56743201 0x5602314 (by decide +kernel)
theorem n06692 : Solved ⟨8,0x6042410c342a1907,0,0x0⟩ :=
  smaller 0x75643120 0x6453201 7 (by decide +kernel)
theorem n06688 : Solved ⟨7,0x42410c342a1907,1,0x1000101100000000000000000⟩ :=
  fork (s:=⟨7,0x42410c342a1907,1,0x1000101100000000000000000⟩) (includeChild 68 n06689 (includeChild 72 n06690 (includeChild 80 n06691 (includeChild 96 n06692 (noneLeft _))))) (by decide +kernel)
theorem n06694 : Solved ⟨8,0x4844410c342a1907,0,0x1000100000000000000000000⟩ :=
  identify 903 0xcba9edf857643120 0x4156032 (by decide +kernel)
theorem n06695 : Solved ⟨8,0x5044410c342a1907,0,0x1000000000000000000000000⟩ :=
  smaller 0x67542301 0x6512340 6 (by decide +kernel)
theorem n06696 : Solved ⟨8,0x6044410c342a1907,0,0x0⟩ :=
  identify 760 0xdca9fe8b75643120 0x4165032 (by decide +kernel)
theorem n06693 : Solved ⟨7,0x44410c342a1907,1,0x1000101000000000000000000⟩ :=
  fork (s:=⟨7,0x44410c342a1907,1,0x1000101000000000000000000⟩) (includeChild 72 n06694 (includeChild 80 n06695 (includeChild 96 n06696 (noneLeft _)))) (by decide +kernel)
theorem n06697 : Solved ⟨7,0x48410c342a1907,1,0x1000100000000000000000000⟩ :=
  smaller 0x6542301 0x6512340 6 (by decide +kernel)
theorem n06698 : Solved ⟨7,0x50410c342a1907,1,0x1000000000000000000000000⟩ :=
  smaller 0x6542301 0x6512340 6 (by decide +kernel)
theorem n06699 : Solved ⟨7,0x60410c342a1907,1,0x0⟩ :=
  fork (s:=⟨7,0x60410c342a1907,1,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n06687 : Solved ⟨6,0x410c342a1907,2,0x1000101140000000000000000⟩ :=
  fork (s:=⟨6,0x410c342a1907,2,0x1000101140000000000000000⟩) (includeChild 66 n06688 (includeChild 68 n06693 (includeChild 72 n06697 (includeChild 80 n06698 (includeChild 96 n06699 (noneLeft _)))))) (by decide +kernel)
theorem n06700 : Solved ⟨6,0x420c342a1907,2,0x1000101100000000000000000⟩ :=
  smaller 0x543120 0x6453201 5 (by decide +kernel)
theorem n06703 : Solved ⟨8,0x5048440c342a1907,0,0x1000000000000000000000000⟩ :=
  smaller 0x56742301 0x6512340 5 (by decide +kernel)
theorem n06704 : Solved ⟨8,0x6048440c342a1907,0,0x0⟩ :=
  smaller 0x76543120 0x6453201 7 (by decide +kernel)
theorem n06702 : Solved ⟨7,0x48440c342a1907,1,0x1000100000000000000000000⟩ :=
  fork (s:=⟨7,0x48440c342a1907,1,0x1000100000000000000000000⟩) (includeChild 80 n06703 (includeChild 96 n06704 (noneLeft _))) (by decide +kernel)
theorem n06705 : Solved ⟨7,0x50440c342a1907,1,0x1000000000000000000000000⟩ :=
  smaller 0x5642301 0x6512340 5 (by decide +kernel)
theorem n06706 : Solved ⟨7,0x60440c342a1907,1,0x0⟩ :=
  smaller 0x6543120 0x6453201 6 (by decide +kernel)
theorem n06701 : Solved ⟨6,0x440c342a1907,2,0x1000101000000000000000000⟩ :=
  fork (s:=⟨6,0x440c342a1907,2,0x1000101000000000000000000⟩) (includeChild 72 n06702 (includeChild 80 n06705 (includeChild 96 n06706 (noneLeft _)))) (by decide +kernel)
theorem n06707 : Solved ⟨6,0x480c342a1907,2,0x1000100000000000000000000⟩ :=
  smaller 0x542301 0x6512340 5 (by decide +kernel)
theorem n06708 : Solved ⟨6,0x500c342a1907,2,0x1000000000000000000000000⟩ :=
  smaller 0x542301 0x6512340 5 (by decide +kernel)
theorem n06709 : Solved ⟨6,0x600c342a1907,2,0x0⟩ :=
  smaller 0x543120 0x6453201 5 (by decide +kernel)
theorem n06662 : Solved ⟨5,0xc342a1907,3,0x1000101160000000200040000⟩ :=
  fork (s:=⟨5,0xc342a1907,3,0x1000101160000000200040000⟩) (includeChild 18 n06663 (includeChild 33 n06686 (includeChild 65 n06687 (includeChild 66 n06700 (includeChild 68 n06701 (includeChild 72 n06707 (includeChild 80 n06708 (includeChild 96 n06709 (noneLeft _))))))))) (by decide +kernel)
theorem n06710 : Solved ⟨5,0x12342a1907,3,0x1000101160000000200000000⟩ :=
  smaller 0x42310 0x6534120 4 (by decide +kernel)
theorem n06711 : Solved ⟨5,0x21342a1907,3,0x1000101160000000000000000⟩ :=
  smaller 0x43120 0x6453201 4 (by decide +kernel)
theorem n06715 : Solved ⟨8,0x48444241342a1907,0,0x1000100000000000000000000⟩ :=
  identify 1046 0xdcfe98ba54763120 0x4510326 (by decide +kernel)
theorem n06716 : Solved ⟨8,0x50444241342a1907,0,0x1000000000000000000000000⟩ :=
  smaller 0x75642310 0x6534120 7 (by decide +kernel)
theorem n06717 : Solved ⟨8,0x60444241342a1907,0,0x0⟩ :=
  smaller 0x76453120 0x6453201 7 (by decide +kernel)
theorem n06714 : Solved ⟨7,0x444241342a1907,1,0x1000101000000000000000000⟩ :=
  fork (s:=⟨7,0x444241342a1907,1,0x1000101000000000000000000⟩) (includeChild 72 n06715 (includeChild 80 n06716 (includeChild 96 n06717 (noneLeft _)))) (by decide +kernel)
theorem n06719 : Solved ⟨8,0x50484241342a1907,0,0x1000000000000000000000000⟩ :=
  smaller 0x57643201 0x6521430 6 (by decide +kernel)
theorem n06720 : Solved ⟨8,0x60484241342a1907,0,0x0⟩ :=
  smaller 0x76453120 0x6453201 7 (by decide +kernel)
theorem n06718 : Solved ⟨7,0x484241342a1907,1,0x1000100000000000000000000⟩ :=
  fork (s:=⟨7,0x484241342a1907,1,0x1000100000000000000000000⟩) (includeChild 80 n06719 (includeChild 96 n06720 (noneLeft _))) (by decide +kernel)
theorem n06722 : Solved ⟨8,0x60504241342a1907,0,0x0⟩ :=
  identify 924 0xdcbae9f865741230 0x3241506 (by decide +kernel)
theorem n06721 : Solved ⟨7,0x504241342a1907,1,0x1000000000000000000000000⟩ :=
  fork (s:=⟨7,0x504241342a1907,1,0x1000000000000000000000000⟩) (includeChild 96 n06722 (noneLeft _)) (by decide +kernel)
theorem n06723 : Solved ⟨7,0x604241342a1907,1,0x0⟩ :=
  smaller 0x6453120 0x6453201 6 (by decide +kernel)
theorem n06713 : Solved ⟨6,0x4241342a1907,2,0x1000101100000000000000000⟩ :=
  fork (s:=⟨6,0x4241342a1907,2,0x1000101100000000000000000⟩) (includeChild 68 n06714 (includeChild 72 n06718 (includeChild 80 n06721 (includeChild 96 n06723 (noneLeft _))))) (by decide +kernel)
theorem n06724 : Solved ⟨6,0x4441342a1907,2,0x1000101000000000000000000⟩ :=
  smaller 0x542310 0x6534120 5 (by decide +kernel)
theorem n06725 : Solved ⟨6,0x4841342a1907,2,0x1000100000000000000000000⟩ :=
  smaller 0x543201 0x6521430 5 (by decide +kernel)
theorem n06726 : Solved ⟨6,0x5041342a1907,2,0x1000000000000000000000000⟩ :=
  smaller 0x542310 0x6534120 5 (by decide +kernel)
theorem n06727 : Solved ⟨6,0x6041342a1907,2,0x0⟩ :=
  fork (s:=⟨6,0x6041342a1907,2,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n06712 : Solved ⟨5,0x41342a1907,3,0x1000101140000000000000000⟩ :=
  fork (s:=⟨5,0x41342a1907,3,0x1000101140000000000000000⟩) (includeChild 66 n06713 (includeChild 68 n06724 (includeChild 72 n06725 (includeChild 80 n06726 (includeChild 96 n06727 (noneLeft _)))))) (by decide +kernel)
theorem n06728 : Solved ⟨5,0x42342a1907,3,0x1000101100000000000000000⟩ :=
  smaller 0x43120 0x6453201 4 (by decide +kernel)
theorem n06729 : Solved ⟨5,0x44342a1907,3,0x1000101000000000000000000⟩ :=
  smaller 0x42310 0x6534120 4 (by decide +kernel)
theorem n06730 : Solved ⟨5,0x48342a1907,3,0x1000100000000000000000000⟩ :=
  smaller 0x43201 0x6521430 4 (by decide +kernel)
theorem n06733 : Solved ⟨7,0x21124c342a1907,0,0x1000100060000000000000000⟩ :=
  identify 217 0xfedb8c7a95643120 0x6415032 (by decide +kernel)
theorem n06734 : Solved ⟨7,0x41124c342a1907,0,0x1000100040000000000000000⟩ :=
  identify 398 0xfedcb87a96543210 0x6541032 (by decide +kernel)
theorem n06735 : Solved ⟨7,0x42124c342a1907,0,0x1000100000000000000000000⟩ :=
  identify 515 0xfedc87ba96543210 0x6504321 (by decide +kernel)
theorem n06736 : Solved ⟨7,0x50124c342a1907,0,0x1000000000000000000000000⟩ :=
  smaller 0x6542301 0x6512340 6 (by decide +kernel)
theorem n06737 : Solved ⟨7,0x60124c342a1907,0,0x0⟩ :=
  smaller 0x6541032 0x6042315 6 (by decide +kernel)
theorem n06732 : Solved ⟨6,0x124c342a1907,1,0x1000100060000000200000000⟩ :=
  fork (s:=⟨6,0x124c342a1907,1,0x1000100060000000200000000⟩) (includeChild 33 n06733 (includeChild 65 n06734 (includeChild 66 n06735 (includeChild 80 n06736 (includeChild 96 n06737 (noneLeft _)))))) (by decide +kernel)
theorem n06738 : Solved ⟨6,0x214c342a1907,1,0x1000100060000000000000000⟩ :=
  smaller 0x543120 0x6453201 5 (by decide +kernel)
theorem n06740 : Solved ⟨7,0x42414c342a1907,0,0x1000100000000000000000000⟩ :=
  identify 1026 0xcbedf87a96531240 0x4561032 (by decide +kernel)
theorem n06741 : Solved ⟨7,0x50414c342a1907,0,0x1000000000000000000000000⟩ :=
  smaller 0x6542301 0x6512340 6 (by decide +kernel)
theorem n06742 : Solved ⟨7,0x60414c342a1907,0,0x0⟩ :=
  identify 761 0xdc98fe7ba6531204 0x4165032 (by decide +kernel)
theorem n06739 : Solved ⟨6,0x414c342a1907,1,0x1000100040000000000000000⟩ :=
  fork (s:=⟨6,0x414c342a1907,1,0x1000100040000000000000000⟩) (includeChild 66 n06740 (includeChild 80 n06741 (includeChild 96 n06742 (noneLeft _)))) (by decide +kernel)
theorem n06743 : Solved ⟨6,0x424c342a1907,1,0x1000100000000000000000000⟩ :=
  smaller 0x543120 0x6453201 5 (by decide +kernel)
theorem n06744 : Solved ⟨6,0x504c342a1907,1,0x1000000000000000000000000⟩ :=
  smaller 0x542301 0x6512340 5 (by decide +kernel)
theorem n06745 : Solved ⟨6,0x524c342a1907,0,0x3000000020000000200000000⟩ :=
  identify 762 0xfedc76ab89452310 0x6503412 (by decide +kernel)
theorem n06746 : Solved ⟨6,0x604c342a1907,1,0x0⟩ :=
  smaller 0x543120 0x6453201 5 (by decide +kernel)
theorem n06747 : Solved ⟨6,0x614c342a1907,0,0x100040000000000040000⟩ :=
  smaller 0x543120 0x6453201 5 (by decide +kernel)
theorem n06731 : Solved ⟨5,0x4c342a1907,2,0x3000500060000000200040000⟩ :=
  fork (s:=⟨5,0x4c342a1907,2,0x3000500060000000200040000⟩) (includeChild 18 n06732 (includeChild 33 n06738 (includeChild 65 n06739 (includeChild 66 n06743 (includeChild 80 n06744 (includeChild 82 n06745 (includeChild 96 n06746 (includeChild 97 n06747 (noneLeft _))))))))) (by decide +kernel)
theorem n06748 : Solved ⟨5,0x50342a1907,3,0x1000000000000000000000000⟩ :=
  smaller 0x42310 0x6534120 4 (by decide +kernel)
theorem n06749 : Solved ⟨5,0x52342a1907,2,0x3000001120000000200001000⟩ :=
  smaller 0x42310 0x6534120 4 (by decide +kernel)
theorem n06750 : Solved ⟨5,0x60342a1907,3,0x0⟩ :=
  smaller 0x43120 0x6453201 4 (by decide +kernel)
theorem n06751 : Solved ⟨5,0x61342a1907,2,0x101140000000000041000⟩ :=
  smaller 0x43120 0x6453201 4 (by decide +kernel)
theorem n06661 : Solved ⟨4,0x342a1907,4,0x3000511160000000200041000⟩ :=
  fork (s:=⟨4,0x342a1907,4,0x3000511160000000200041000⟩) (includeChild 12 n06662 (includeChild 18 n06710 (includeChild 33 n06711 (includeChild 65 n06712 (includeChild 66 n06728 (includeChild 68 n06729 (includeChild 72 n06730 (includeChild 76 n06731 (includeChild 80 n06748 (includeChild 82 n06749 (includeChild 96 n06750 (includeChild 97 n06751 (noneLeft _))))))))))))) (by decide +kernel)
end Prism.Frontier
end

section
set_option genInjectivity false
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 16384
namespace Prism.Frontier
theorem n06756 : Solved ⟨8,0x50484442412a1907,1,0x1000000000000000000000000⟩ :=
  overfull 6 (by decide +kernel)
theorem n06757 : Solved ⟨8,0x60484442412a1907,1,0x0⟩ :=
  overfull 6 (by decide +kernel)
theorem n06755 : Solved ⟨7,0x484442412a1907,2,0x1000100000000000000000000⟩ :=
  fork (s:=⟨7,0x484442412a1907,2,0x1000100000000000000000000⟩) (includeChild 80 n06756 (includeChild 96 n06757 (noneLeft _))) (by decide +kernel)
theorem n06759 : Solved ⟨8,0x60504442412a1907,1,0x0⟩ :=
  overfull 6 (by decide +kernel)
theorem n06758 : Solved ⟨7,0x504442412a1907,2,0x1000000000000000000000000⟩ :=
  fork (s:=⟨7,0x504442412a1907,2,0x1000000000000000000000000⟩) (includeChild 96 n06759 (noneLeft _)) (by decide +kernel)
theorem n06760 : Solved ⟨7,0x604442412a1907,2,0x0⟩ :=
  smaller 0x6534120 0x6453201 6 (by decide +kernel)
theorem n06754 : Solved ⟨6,0x4442412a1907,3,0x1000101000000000000000000⟩ :=
  fork (s:=⟨6,0x4442412a1907,3,0x1000101000000000000000000⟩) (includeChild 72 n06755 (includeChild 80 n06758 (includeChild 96 n06760 (noneLeft _)))) (by decide +kernel)
theorem n06762 : Solved ⟨7,0x504842412a1907,2,0x1000000000000000000000000⟩ :=
  smaller 0x4653201 0x6521430 5 (by decide +kernel)
theorem n06763 : Solved ⟨7,0x604842412a1907,2,0x0⟩ :=
  smaller 0x6534120 0x6453201 6 (by decide +kernel)
theorem n06761 : Solved ⟨6,0x4842412a1907,3,0x1000100000000000000000000⟩ :=
  fork (s:=⟨6,0x4842412a1907,3,0x1000100000000000000000000⟩) (includeChild 80 n06762 (includeChild 96 n06763 (noneLeft _))) (by decide +kernel)
theorem n06765 : Solved ⟨7,0x605042412a1907,2,0x0⟩ :=
  fork (s:=⟨7,0x605042412a1907,2,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n06764 : Solved ⟨6,0x5042412a1907,3,0x1000000000000000000000000⟩ :=
  fork (s:=⟨6,0x5042412a1907,3,0x1000000000000000000000000⟩) (includeChild 96 n06765 (noneLeft _)) (by decide +kernel)
theorem n06766 : Solved ⟨6,0x6042412a1907,3,0x0⟩ :=
  smaller 0x534120 0x6453201 5 (by decide +kernel)
theorem n06753 : Solved ⟨5,0x42412a1907,4,0x1000101100000000000000000⟩ :=
  fork (s:=⟨5,0x42412a1907,4,0x1000101100000000000000000⟩) (includeChild 68 n06754 (includeChild 72 n06761 (includeChild 80 n06764 (includeChild 96 n06766 (noneLeft _))))) (by decide +kernel)
theorem n06768 : Solved ⟨6,0x4844412a1907,3,0x1000100000000000000000000⟩ :=
  smaller 0x453201 0x6521430 4 (by decide +kernel)
theorem n06770 : Solved ⟨7,0x605044412a1907,2,0x0⟩ :=
  fork (s:=⟨7,0x605044412a1907,2,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n06769 : Solved ⟨6,0x5044412a1907,3,0x1000000000000000000000000⟩ :=
  fork (s:=⟨6,0x5044412a1907,3,0x1000000000000000000000000⟩) (includeChild 96 n06770 (noneLeft _)) (by decide +kernel)
theorem n06771 : Solved ⟨6,0x6044412a1907,3,0x0⟩ :=
  fork (s:=⟨6,0x6044412a1907,3,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n06767 : Solved ⟨5,0x44412a1907,4,0x1000101000000000000000000⟩ :=
  fork (s:=⟨5,0x44412a1907,4,0x1000101000000000000000000⟩) (includeChild 72 n06768 (includeChild 80 n06769 (includeChild 96 n06771 (noneLeft _)))) (by decide +kernel)
theorem n06772 : Solved ⟨5,0x48412a1907,4,0x1000100000000000000000000⟩ :=
  smaller 0x43201 0x6521430 4 (by decide +kernel)
theorem n06773 : Solved ⟨5,0x50412a1907,4,0x1000000000000000000000000⟩ :=
  smaller 0x43201 0x6521430 4 (by decide +kernel)
theorem n06774 : Solved ⟨5,0x60412a1907,4,0x0⟩ :=
  fork (s:=⟨5,0x60412a1907,4,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n06752 : Solved ⟨4,0x412a1907,5,0x1000101140000000000000000⟩ :=
  fork (s:=⟨4,0x412a1907,5,0x1000101140000000000000000⟩) (includeChild 66 n06753 (includeChild 68 n06767 (includeChild 72 n06772 (includeChild 80 n06773 (includeChild 96 n06774 (noneLeft _)))))) (by decide +kernel)
theorem n06775 : Solved ⟨4,0x422a1907,5,0x1000101100000000000000000⟩ :=
  smaller 0x3120 0x6453201 3 (by decide +kernel)
theorem n06777 : Solved ⟨5,0x48442a1907,4,0x1000100000000000000000000⟩ :=
  smaller 0x34201 0x6521430 3 (by decide +kernel)
theorem n06779 : Solved ⟨6,0x6050442a1907,3,0x0⟩ :=
  fork (s:=⟨6,0x6050442a1907,3,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n06778 : Solved ⟨5,0x50442a1907,4,0x1000000000000000000000000⟩ :=
  fork (s:=⟨5,0x50442a1907,4,0x1000000000000000000000000⟩) (includeChild 96 n06779 (noneLeft _)) (by decide +kernel)
theorem n06780 : Solved ⟨5,0x60442a1907,4,0x0⟩ :=
  smaller 0x43120 0x6453201 4 (by decide +kernel)
theorem n06776 : Solved ⟨4,0x442a1907,5,0x1000101000000000000000000⟩ :=
  fork (s:=⟨4,0x442a1907,5,0x1000101000000000000000000⟩) (includeChild 72 n06777 (includeChild 80 n06778 (includeChild 96 n06780 (noneLeft _)))) (by decide +kernel)
theorem n06781 : Solved ⟨4,0x482a1907,5,0x1000100000000000000000000⟩ :=
  smaller 0x3201 0x6521430 3 (by decide +kernel)
theorem n06786 : Solved ⟨8,0x242114124c2a1907,0,0x1000100060001000000000000⟩ :=
  identify 207 0xfedbc98a45673120 0x6451032 (by decide +kernel)
theorem n06787 : Solved ⟨8,0x302114124c2a1907,0,0x1000100060000000000000000⟩ :=
  identify 505 0xfedc89ab67453201 0x6501234 (by decide +kernel)
theorem n06788 : Solved ⟨8,0x412114124c2a1907,0,0x1000100040000000000000000⟩ :=
  identify 511 0xdcfeb98a67542310 0x5642130 (by decide +kernel)
theorem n06789 : Solved ⟨8,0x422114124c2a1907,0,0x1000100000000000000000000⟩ :=
  identify 368 0xdcfeb98a67542310 0x5642031 (by decide +kernel)
theorem n06790 : Solved ⟨8,0x502114124c2a1907,0,0x1000000000000000000000000⟩ :=
  identify 523 0xfedc89ab76453201 0x6501234 (by decide +kernel)
theorem n06791 : Solved ⟨8,0x602114124c2a1907,0,0x0⟩ :=
  identify 386 0xfec98dab74563102 0x6410523 (by decide +kernel)
theorem n06785 : Solved ⟨7,0x2114124c2a1907,1,0x1000100060001001000000000⟩ :=
  fork (s:=⟨7,0x2114124c2a1907,1,0x1000100060001001000000000⟩) (includeChild 36 n06786 (includeChild 48 n06787 (includeChild 65 n06788 (includeChild 66 n06789 (includeChild 80 n06790 (includeChild 96 n06791 (noneLeft _))))))) (by decide +kernel)
theorem n06793 : Solved ⟨8,0x302414124c2a1907,0,0x1000100060000000000000000⟩ :=
  identify 419 0xfed98cab76453012 0x6051342 (by decide +kernel)
theorem n06794 : Solved ⟨8,0x412414124c2a1907,0,0x1000100040000000000000000⟩ :=
  smaller 0x67452310 0x5643120 6 (by decide +kernel)
theorem n06795 : Solved ⟨8,0x422414124c2a1907,0,0x1000100000000000000000000⟩ :=
  identify 433 0xfedc98ba76453210 0x6504312 (by decide +kernel)
theorem n06796 : Solved ⟨8,0x502414124c2a1907,0,0x1000000000000000000000000⟩ :=
  identify 458 0xfe98dcab76453012 0x6051342 (by decide +kernel)
theorem n06797 : Solved ⟨8,0x602414124c2a1907,0,0x0⟩ :=
  identify 397 0xfe98acdb74563012 0x6014532 (by decide +kernel)
theorem n06792 : Solved ⟨7,0x2414124c2a1907,1,0x1000100060001000000000000⟩ :=
  fork (s:=⟨7,0x2414124c2a1907,1,0x1000100060001000000000000⟩) (includeChild 48 n06793 (includeChild 65 n06794 (includeChild 66 n06795 (includeChild 80 n06796 (includeChild 96 n06797 (noneLeft _)))))) (by decide +kernel)
theorem n06799 : Solved ⟨8,0x413014124c2a1907,0,0x1000100040000000000000000⟩ :=
  smaller 0x67452310 0x5643120 6 (by decide +kernel)
theorem n06800 : Solved ⟨8,0x423014124c2a1907,0,0x1000100000000000000000000⟩ :=
  smaller 0x67452310 0x5643120 6 (by decide +kernel)
theorem n06801 : Solved ⟨8,0x503014124c2a1907,0,0x1000000000000000000000000⟩ :=
  overfull 4 (by decide +kernel)
theorem n06802 : Solved ⟨8,0x603014124c2a1907,0,0x0⟩ :=
  identify 671 0xfe98adcb74653012 0x6015324 (by decide +kernel)
theorem n06798 : Solved ⟨7,0x3014124c2a1907,1,0x1000100060000000000000000⟩ :=
  fork (s:=⟨7,0x3014124c2a1907,1,0x1000100060000000000000000⟩) (includeChild 65 n06799 (includeChild 66 n06800 (includeChild 80 n06801 (includeChild 96 n06802 (noneLeft _))))) (by decide +kernel)
theorem n06803 : Solved ⟨7,0x4114124c2a1907,1,0x1000100040000000000000000⟩ :=
  smaller 0x6452310 0x5643120 6 (by decide +kernel)
theorem n06804 : Solved ⟨7,0x4214124c2a1907,1,0x1000100000000000000000000⟩ :=
  smaller 0x6452310 0x5643120 6 (by decide +kernel)
theorem n06805 : Solved ⟨7,0x5014124c2a1907,1,0x1000000000000000000000000⟩ :=
  smaller 0x6452310 0x5643120 6 (by decide +kernel)
theorem n06806 : Solved ⟨7,0x6014124c2a1907,1,0x0⟩ :=
  fork (s:=⟨7,0x6014124c2a1907,1,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n06784 : Solved ⟨6,0x14124c2a1907,2,0x1000100060001001200000000⟩ :=
  fork (s:=⟨6,0x14124c2a1907,2,0x1000100060001001200000000⟩) (includeChild 33 n06785 (includeChild 36 n06792 (includeChild 48 n06798 (includeChild 65 n06803 (includeChild 66 n06804 (includeChild 80 n06805 (includeChild 96 n06806 (noneLeft _)))))))) (by decide +kernel)
theorem n06808 : Solved ⟨7,0x2421124c2a1907,1,0x1000100060001000000000000⟩ :=
  smaller 0x4653120 0x6453201 5 (by decide +kernel)
theorem n06810 : Solved ⟨8,0x413021124c2a1907,0,0x1000100040000000000000000⟩ :=
  identify 1039 0xfea9cd8b76453012 0x6245130 (by decide +kernel)
theorem n06811 : Solved ⟨8,0x423021124c2a1907,0,0x1000100000000000000000000⟩ :=
  smaller 0x76453120 0x6453201 7 (by decide +kernel)
theorem n06812 : Solved ⟨8,0x503021124c2a1907,0,0x1000000000000000000000000⟩ :=
  identify 1040 0xfebad89c75643021 0x6250134 (by decide +kernel)
theorem n06813 : Solved ⟨8,0x603021124c2a1907,0,0x0⟩ :=
  smaller 0x76453120 0x6453201 7 (by decide +kernel)
theorem n06809 : Solved ⟨7,0x3021124c2a1907,1,0x1000100060000000000000000⟩ :=
  fork (s:=⟨7,0x3021124c2a1907,1,0x1000100060000000000000000⟩) (includeChild 65 n06810 (includeChild 66 n06811 (includeChild 80 n06812 (includeChild 96 n06813 (noneLeft _))))) (by decide +kernel)
theorem n06815 : Solved ⟨8,0x424121124c2a1907,0,0x1000100000000000000000000⟩ :=
  smaller 0x54762130 0x5463102 5 (by decide +kernel)
theorem n06816 : Solved ⟨8,0x504121124c2a1907,0,0x1000000000000000000000000⟩ :=
  identify 513 0xeda9cf8b57462301 0x5246130 (by decide +kernel)
theorem n06817 : Solved ⟨8,0x604121124c2a1907,0,0x0⟩ :=
  identify 370 0xdca9ef8b47561302 0x4256130 (by decide +kernel)
theorem n06814 : Solved ⟨7,0x4121124c2a1907,1,0x1000100040000000000000000⟩ :=
  fork (s:=⟨7,0x4121124c2a1907,1,0x1000100040000000000000000⟩) (includeChild 66 n06815 (includeChild 80 n06816 (includeChild 96 n06817 (noneLeft _)))) (by decide +kernel)
theorem n06818 : Solved ⟨7,0x4221124c2a1907,1,0x1000100000000000000000000⟩ :=
  smaller 0x6453120 0x6453201 6 (by decide +kernel)
theorem n06820 : Solved ⟨8,0x605021124c2a1907,0,0x0⟩ :=
  identify 758 0xbadef98c64753012 0x2456103 (by decide +kernel)
theorem n06819 : Solved ⟨7,0x5021124c2a1907,1,0x1000000000000000000000000⟩ :=
  fork (s:=⟨7,0x5021124c2a1907,1,0x1000000000000000000000000⟩) (includeChild 96 n06820 (noneLeft _)) (by decide +kernel)
theorem n06821 : Solved ⟨7,0x6021124c2a1907,1,0x0⟩ :=
  smaller 0x6453120 0x6453201 6 (by decide +kernel)
theorem n06807 : Solved ⟨6,0x21124c2a1907,2,0x1000100060001001000000000⟩ :=
  fork (s:=⟨6,0x21124c2a1907,2,0x1000100060001001000000000⟩) (includeChild 36 n06808 (includeChild 48 n06809 (includeChild 65 n06814 (includeChild 66 n06818 (includeChild 80 n06819 (includeChild 96 n06821 (noneLeft _))))))) (by decide +kernel)
theorem n06824 : Solved ⟨8,0x413024124c2a1907,0,0x1000100040000000000000000⟩ :=
  identify 381 0xfecd98ab76453120 0x6451023 (by decide +kernel)
theorem n06825 : Solved ⟨8,0x423024124c2a1907,0,0x1000100000000000000000000⟩ :=
  smaller 0x64571230 0x4563012 5 (by decide +kernel)
theorem n06826 : Solved ⟨8,0x503024124c2a1907,0,0x1000000000000000000000000⟩ :=
  identify 514 0xfe98dacb75643012 0x6051324 (by decide +kernel)
theorem n06827 : Solved ⟨8,0x603024124c2a1907,0,0x0⟩ :=
  identify 527 0xfe98dabc74653102 0x6041235 (by decide +kernel)
theorem n06823 : Solved ⟨7,0x3024124c2a1907,1,0x1000100060000000000000000⟩ :=
  fork (s:=⟨7,0x3024124c2a1907,1,0x1000100060000000000000000⟩) (includeChild 65 n06824 (includeChild 66 n06825 (includeChild 80 n06826 (includeChild 96 n06827 (noneLeft _))))) (by decide +kernel)
theorem n06829 : Solved ⟨8,0x424124124c2a1907,0,0x1000100000000000000000000⟩ :=
  smaller 0x54762130 0x5463102 5 (by decide +kernel)
theorem n06830 : Solved ⟨8,0x504124124c2a1907,0,0x1000000000000000000000000⟩ :=
  smaller 0x57462130 0x5463102 6 (by decide +kernel)
theorem n06831 : Solved ⟨8,0x604124124c2a1907,0,0x0⟩ :=
  smaller 0x75462130 0x5463102 7 (by decide +kernel)
theorem n06828 : Solved ⟨7,0x4124124c2a1907,1,0x1000100040000000000000000⟩ :=
  fork (s:=⟨7,0x4124124c2a1907,1,0x1000100040000000000000000⟩) (includeChild 66 n06829 (includeChild 80 n06830 (includeChild 96 n06831 (noneLeft _)))) (by decide +kernel)
theorem n06832 : Solved ⟨7,0x4224124c2a1907,1,0x1000100000000000000000000⟩ :=
  smaller 0x4561230 0x4563012 5 (by decide +kernel)
theorem n06834 : Solved ⟨8,0x605024124c2a1907,0,0x0⟩ :=
  identify 775 0x98efdbac75641023 0x564213 (by decide +kernel)
theorem n06833 : Solved ⟨7,0x5024124c2a1907,1,0x1000000000000000000000000⟩ :=
  fork (s:=⟨7,0x5024124c2a1907,1,0x1000000000000000000000000⟩) (includeChild 96 n06834 (noneLeft _)) (by decide +kernel)
theorem n06835 : Solved ⟨7,0x6024124c2a1907,1,0x0⟩ :=
  fork (s:=⟨7,0x6024124c2a1907,1,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n06822 : Solved ⟨6,0x24124c2a1907,2,0x1000100060001000000000000⟩ :=
  fork (s:=⟨6,0x24124c2a1907,2,0x1000100060001000000000000⟩) (includeChild 48 n06823 (includeChild 65 n06828 (includeChild 66 n06832 (includeChild 80 n06833 (includeChild 96 n06835 (noneLeft _)))))) (by decide +kernel)
theorem n06837 : Solved ⟨7,0x4130124c2a1907,1,0x1000100040000000000000000⟩ :=
  smaller 0x5462130 0x5463102 5 (by decide +kernel)
theorem n06839 : Solved ⟨8,0x504230124c2a1907,0,0x1000000000000000000000000⟩ :=
  identify 486 0xed98bafc57642013 0x5026341 (by decide +kernel)
theorem n06840 : Solved ⟨8,0x604230124c2a1907,0,0x0⟩ :=
  identify 1025 0xba98edfc57460312 0x2054631 (by decide +kernel)
theorem n06838 : Solved ⟨7,0x4230124c2a1907,1,0x1000100000000000000000000⟩ :=
  fork (s:=⟨7,0x4230124c2a1907,1,0x1000100000000000000000000⟩) (includeChild 80 n06839 (includeChild 96 n06840 (noneLeft _))) (by decide +kernel)
theorem n06842 : Solved ⟨8,0x605030124c2a1907,0,0x0⟩ :=
  identify 1043 0x98cbefda75640132 0x256314 (by decide +kernel)
theorem n06841 : Solved ⟨7,0x5030124c2a1907,1,0x1000000000000000000000000⟩ :=
  fork (s:=⟨7,0x5030124c2a1907,1,0x1000000000000000000000000⟩) (includeChild 96 n06842 (noneLeft _)) (by decide +kernel)
theorem n06843 : Solved ⟨7,0x6030124c2a1907,1,0x0⟩ :=
  fork (s:=⟨7,0x6030124c2a1907,1,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n06836 : Solved ⟨6,0x30124c2a1907,2,0x1000100060000000000000000⟩ :=
  fork (s:=⟨6,0x30124c2a1907,2,0x1000100060000000000000000⟩) (includeChild 65 n06837 (includeChild 66 n06838 (includeChild 80 n06841 (includeChild 96 n06843 (noneLeft _))))) (by decide +kernel)
theorem n06844 : Solved ⟨6,0x41124c2a1907,2,0x1000100040000000000000000⟩ :=
  smaller 0x452130 0x5463102 5 (by decide +kernel)
theorem n06847 : Solved ⟨8,0x605042124c2a1907,0,0x0⟩ :=
  smaller 0x64751230 0x4563012 5 (by decide +kernel)
theorem n06846 : Solved ⟨7,0x5042124c2a1907,1,0x1000000000000000000000000⟩ :=
  fork (s:=⟨7,0x5042124c2a1907,1,0x1000000000000000000000000⟩) (includeChild 96 n06847 (noneLeft _)) (by decide +kernel)
theorem n06848 : Solved ⟨7,0x6042124c2a1907,1,0x0⟩ :=
  smaller 0x4651230 0x4563012 5 (by decide +kernel)
theorem n06845 : Solved ⟨6,0x42124c2a1907,2,0x1000100000000000000000000⟩ :=
  fork (s:=⟨6,0x42124c2a1907,2,0x1000100000000000000000000⟩) (includeChild 80 n06846 (includeChild 96 n06848 (noneLeft _))) (by decide +kernel)
theorem n06850 : Solved ⟨7,0x6050124c2a1907,1,0x0⟩ :=
  fork (s:=⟨7,0x6050124c2a1907,1,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n06849 : Solved ⟨6,0x50124c2a1907,2,0x1000000000000000000000000⟩ :=
  fork (s:=⟨6,0x50124c2a1907,2,0x1000000000000000000000000⟩) (includeChild 96 n06850 (noneLeft _)) (by decide +kernel)
theorem n06851 : Solved ⟨6,0x60124c2a1907,2,0x0⟩ :=
  fork (s:=⟨6,0x60124c2a1907,2,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n06783 : Solved ⟨5,0x124c2a1907,3,0x1000100060001001200100000⟩ :=
  fork (s:=⟨5,0x124c2a1907,3,0x1000100060001001200100000⟩) (includeChild 20 n06784 (includeChild 33 n06807 (includeChild 36 n06822 (includeChild 48 n06836 (includeChild 65 n06844 (includeChild 66 n06845 (includeChild 80 n06849 (includeChild 96 n06851 (noneLeft _))))))))) (by decide +kernel)
theorem n06852 : Solved ⟨5,0x144c2a1907,3,0x1000100060001001200000000⟩ :=
  smaller 0x42310 0x5643120 4 (by decide +kernel)
theorem n06853 : Solved ⟨5,0x214c2a1907,3,0x1000100060001001000000000⟩ :=
  smaller 0x43120 0x6453201 4 (by decide +kernel)
theorem n06854 : Solved ⟨5,0x244c2a1907,3,0x1000100060001000000000000⟩ :=
  smaller 0x43120 0x6453201 4 (by decide +kernel)
theorem n06856 : Solved ⟨6,0x41304c2a1907,2,0x1000100040000000000000000⟩ :=
  smaller 0x452310 0x5643120 4 (by decide +kernel)
theorem n06857 : Solved ⟨6,0x42304c2a1907,2,0x1000100000000000000000000⟩ :=
  smaller 0x452310 0x5643120 4 (by decide +kernel)
theorem n06859 : Solved ⟨7,0x6050304c2a1907,1,0x0⟩ :=
  fork (s:=⟨7,0x6050304c2a1907,1,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n06858 : Solved ⟨6,0x50304c2a1907,2,0x1000000000000000000000000⟩ :=
  fork (s:=⟨6,0x50304c2a1907,2,0x1000000000000000000000000⟩) (includeChild 96 n06859 (noneLeft _)) (by decide +kernel)
theorem n06860 : Solved ⟨6,0x60304c2a1907,2,0x0⟩ :=
  smaller 0x543120 0x6453201 5 (by decide +kernel)
theorem n06855 : Solved ⟨5,0x304c2a1907,3,0x1000100060000000000000000⟩ :=
  fork (s:=⟨5,0x304c2a1907,3,0x1000100060000000000000000⟩) (includeChild 65 n06856 (includeChild 66 n06857 (includeChild 80 n06858 (includeChild 96 n06860 (noneLeft _))))) (by decide +kernel)
theorem n06861 : Solved ⟨5,0x414c2a1907,3,0x1000100040000000000000000⟩ :=
  smaller 0x42310 0x5643120 4 (by decide +kernel)
theorem n06862 : Solved ⟨5,0x424c2a1907,3,0x1000100000000000000000000⟩ :=
  smaller 0x42310 0x5643120 4 (by decide +kernel)
theorem n06863 : Solved ⟨5,0x504c2a1907,3,0x1000000000000000000000000⟩ :=
  smaller 0x42310 0x5643120 4 (by decide +kernel)
theorem n06864 : Solved ⟨5,0x524c2a1907,2,0x3000000020001001200100000⟩ :=
  smaller 0x23410 0x5634210 3 (by decide +kernel)
theorem n06865 : Solved ⟨5,0x604c2a1907,3,0x0⟩ :=
  smaller 0x43120 0x6453201 4 (by decide +kernel)
theorem n06866 : Solved ⟨5,0x614c2a1907,2,0x100040001001000140000⟩ :=
  smaller 0x13240 0x4365210 3 (by decide +kernel)
theorem n06869 : Solved ⟨7,0x1412704c2a1907,0,0x60000001200000000⟩ :=
  identify 787 0x87dcfeba96510423 0x563214 (by decide +kernel)
theorem n06870 : Solved ⟨7,0x2112704c2a1907,0,0x60000001000000000⟩ :=
  identify 1032 0xa9fecd87b5630412 0x2645103 (by decide +kernel)
theorem n06871 : Solved ⟨7,0x2412704c2a1907,0,0x60000000000000000⟩ :=
  identify 788 0xfe879bdca5634012 0x6013542 (by decide +kernel)
theorem n06872 : Solved ⟨7,0x4112704c2a1907,0,0x40000000000000000⟩ :=
  smaller 0x5642130 0x5463102 6 (by decide +kernel)
theorem n06873 : Solved ⟨7,0x4212704c2a1907,0,0x0⟩ :=
  smaller 0x6503124 0x2013645 6 (by decide +kernel)
theorem n06868 : Solved ⟨6,0x12704c2a1907,1,0x60000001200100000⟩ :=
  fork (s:=⟨6,0x12704c2a1907,1,0x60000001200100000⟩) (includeChild 20 n06869 (includeChild 33 n06870 (includeChild 36 n06871 (includeChild 65 n06872 (includeChild 66 n06873 (noneLeft _)))))) (by decide +kernel)
theorem n06874 : Solved ⟨6,0x14704c2a1907,1,0x60000001200000000⟩ :=
  smaller 0x542310 0x5643120 5 (by decide +kernel)
theorem n06875 : Solved ⟨6,0x21704c2a1907,1,0x60000001000000000⟩ :=
  smaller 0x543120 0x6453201 5 (by decide +kernel)
theorem n06876 : Solved ⟨6,0x24704c2a1907,1,0x60000000000000000⟩ :=
  smaller 0x543120 0x6453201 5 (by decide +kernel)
theorem n06877 : Solved ⟨6,0x41704c2a1907,1,0x40000000000000000⟩ :=
  smaller 0x542310 0x5643120 5 (by decide +kernel)
theorem n06878 : Solved ⟨6,0x42704c2a1907,1,0x0⟩ :=
  smaller 0x542310 0x5643120 5 (by decide +kernel)
theorem n06867 : Solved ⟨5,0x704c2a1907,2,0x60000001200140000⟩ :=
  fork (s:=⟨5,0x704c2a1907,2,0x60000001200140000⟩) (includeChild 18 n06868 (includeChild 20 n06874 (includeChild 33 n06875 (includeChild 36 n06876 (includeChild 65 n06877 (includeChild 66 n06878 (noneLeft _))))))) (by decide +kernel)
theorem n06782 : Solved ⟨4,0x4c2a1907,4,0x10003000500060001001200140000⟩ :=
  fork (s:=⟨4,0x4c2a1907,4,0x10003000500060001001200140000⟩) (includeChild 18 n06783 (includeChild 20 n06852 (includeChild 33 n06853 (includeChild 36 n06854 (includeChild 48 n06855 (includeChild 65 n06861 (includeChild 66 n06862 (includeChild 80 n06863 (includeChild 82 n06864 (includeChild 96 n06865 (includeChild 97 n06866 (includeChild 112 n06867 (noneLeft _))))))))))))) (by decide +kernel)
theorem n06879 : Solved ⟨4,0x502a1907,5,0x1000000000000000000000000⟩ :=
  smaller 0x3201 0x6521430 3 (by decide +kernel)
theorem n06880 : Solved ⟨4,0x522a1907,4,0x13000001120001001200101000⟩ :=
  smaller 0x3201 0x6521430 3 (by decide +kernel)
theorem n06885 : Solved ⟨8,0x2421120c542a1907,0,0x1000001060001000000000000⟩ :=
  identify 218 0xfed8c9ab67543012 0x6051342 (by decide +kernel)
theorem n06886 : Solved ⟨8,0x3021120c542a1907,0,0x1000001060000000000000000⟩ :=
  smaller 0x76453201 0x6521430 7 (by decide +kernel)
theorem n06887 : Solved ⟨8,0x4121120c542a1907,0,0x1000001040000000000000000⟩ :=
  identify 528 0xdcfe9ba867452301 0x5624310 (by decide +kernel)
theorem n06888 : Solved ⟨8,0x4221120c542a1907,0,0x1000001000000000000000000⟩ :=
  identify 405 0xdcfe9b8a67452301 0x5624031 (by decide +kernel)
theorem n06889 : Solved ⟨8,0x4821120c542a1907,0,0x1000000000000000000000000⟩ :=
  smaller 0x76453201 0x6521430 7 (by decide +kernel)
theorem n06890 : Solved ⟨8,0x6021120c542a1907,0,0x0⟩ :=
  identify 400 0xfe8b9dac76453102 0x6031524 (by decide +kernel)
theorem n06884 : Solved ⟨7,0x21120c542a1907,1,0x1000001060001001000000000⟩ :=
  fork (s:=⟨7,0x21120c542a1907,1,0x1000001060001001000000000⟩) (includeChild 36 n06885 (includeChild 48 n06886 (includeChild 65 n06887 (includeChild 66 n06888 (includeChild 72 n06889 (includeChild 96 n06890 (noneLeft _))))))) (by decide +kernel)
theorem n06892 : Solved ⟨8,0x3024120c542a1907,0,0x1000001060000000000000000⟩ :=
  identify 211 0xfed98cba67453102 0x6053124 (by decide +kernel)
theorem n06893 : Solved ⟨8,0x4124120c542a1907,0,0x1000001040000000000000000⟩ :=
  smaller 0x67452310 0x5634120 6 (by decide +kernel)
theorem n06894 : Solved ⟨8,0x4224120c542a1907,0,0x1000001000000000000000000⟩ :=
  identify 462 0xfedc98ab76453210 0x6503412 (by decide +kernel)
theorem n06895 : Solved ⟨8,0x4824120c542a1907,0,0x1000000000000000000000000⟩ :=
  identify 457 0xdc98feba67542103 0x5064123 (by decide +kernel)
theorem n06896 : Solved ⟨8,0x6024120c542a1907,0,0x0⟩ :=
  identify 399 0xfe98abdc75463012 0x6013542 (by decide +kernel)
theorem n06891 : Solved ⟨7,0x24120c542a1907,1,0x1000001060001000000000000⟩ :=
  fork (s:=⟨7,0x24120c542a1907,1,0x1000001060001000000000000⟩) (includeChild 48 n06892 (includeChild 65 n06893 (includeChild 66 n06894 (includeChild 72 n06895 (includeChild 96 n06896 (noneLeft _)))))) (by decide +kernel)
theorem n06897 : Solved ⟨7,0x30120c542a1907,1,0x1000001060000000000000000⟩ :=
  smaller 0x6453201 0x6521430 6 (by decide +kernel)
theorem n06898 : Solved ⟨7,0x41120c542a1907,1,0x1000001040000000000000000⟩ :=
  smaller 0x6452310 0x5634120 6 (by decide +kernel)
theorem n06899 : Solved ⟨7,0x42120c542a1907,1,0x1000001000000000000000000⟩ :=
  smaller 0x6452310 0x5634120 6 (by decide +kernel)
theorem n06900 : Solved ⟨7,0x48120c542a1907,1,0x1000000000000000000000000⟩ :=
  smaller 0x6452310 0x5634120 6 (by decide +kernel)
theorem n06901 : Solved ⟨7,0x60120c542a1907,1,0x0⟩ :=
  fork (s:=⟨7,0x60120c542a1907,1,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n06883 : Solved ⟨6,0x120c542a1907,2,0x1000001060001001200000000⟩ :=
  fork (s:=⟨6,0x120c542a1907,2,0x1000001060001001200000000⟩) (includeChild 33 n06884 (includeChild 36 n06891 (includeChild 48 n06897 (includeChild 65 n06898 (includeChild 66 n06899 (includeChild 72 n06900 (includeChild 96 n06901 (noneLeft _)))))))) (by decide +kernel)
theorem n06904 : Solved ⟨8,0x3024210c542a1907,0,0x1000001060000000000000000⟩ :=
  identify 423 0xfeda98bc54763021 0x6103452 (by decide +kernel)
theorem n06905 : Solved ⟨8,0x4124210c542a1907,0,0x1000001040000000000000000⟩ :=
  identify 844 0x98fecbda75642031 0x1645302 (by decide +kernel)
theorem n06906 : Solved ⟨8,0x4224210c542a1907,0,0x1000001000000000000000000⟩ :=
  identify 1008 0xfecbd8a975643120 0x6450312 (by decide +kernel)
theorem n06907 : Solved ⟨8,0x4824210c542a1907,0,0x1000000000000000000000000⟩ :=
  identify 781 0xa9fecb8d75640231 0x1640532 (by decide +kernel)
theorem n06908 : Solved ⟨8,0x6024210c542a1907,0,0x0⟩ :=
  identify 782 0xa9fedc8b75460231 0x1640352 (by decide +kernel)
theorem n06903 : Solved ⟨7,0x24210c542a1907,1,0x1000001060001000000000000⟩ :=
  fork (s:=⟨7,0x24210c542a1907,1,0x1000001060001000000000000⟩) (includeChild 48 n06904 (includeChild 65 n06905 (includeChild 66 n06906 (includeChild 72 n06907 (includeChild 96 n06908 (noneLeft _)))))) (by decide +kernel)
theorem n06910 : Solved ⟨8,0x4130210c542a1907,0,0x1000001040000000000000000⟩ :=
  identify 530 0xfe98dbca76543201 0x6153420 (by decide +kernel)
theorem n06911 : Solved ⟨8,0x4230210c542a1907,0,0x1000001000000000000000000⟩ :=
  identify 388 0xfe8db9ac75643102 0x6053124 (by decide +kernel)
theorem n06912 : Solved ⟨8,0x4830210c542a1907,0,0x1000000000000000000000000⟩ :=
  identify 525 0xfea9d8cb75643201 0x6150423 (by decide +kernel)
theorem n06913 : Solved ⟨8,0x6030210c542a1907,0,0x0⟩ :=
  identify 526 0xfea9c8db74563201 0x6130425 (by decide +kernel)
theorem n06909 : Solved ⟨7,0x30210c542a1907,1,0x1000001060000000000000000⟩ :=
  fork (s:=⟨7,0x30210c542a1907,1,0x1000001060000000000000000⟩) (includeChild 65 n06910 (includeChild 66 n06911 (includeChild 72 n06912 (includeChild 96 n06913 (noneLeft _))))) (by decide +kernel)
theorem n06915 : Solved ⟨8,0x4241210c542a1907,0,0x1000001000000000000000000⟩ :=
  smaller 0x57642301 0x5612340 6 (by decide +kernel)
theorem n06916 : Solved ⟨8,0x4841210c542a1907,0,0x1000000000000000000000000⟩ :=
  smaller 0x57642301 0x5612340 6 (by decide +kernel)
theorem n06917 : Solved ⟨8,0x6041210c542a1907,0,0x0⟩ :=
  identify 801 0xdc98ebfa75461320 0x4153620 (by decide +kernel)
theorem n06914 : Solved ⟨7,0x41210c542a1907,1,0x1000001040000000000000000⟩ :=
  fork (s:=⟨7,0x41210c542a1907,1,0x1000001040000000000000000⟩) (includeChild 66 n06915 (includeChild 72 n06916 (includeChild 96 n06917 (noneLeft _)))) (by decide +kernel)
theorem n06919 : Solved ⟨8,0x4842210c542a1907,0,0x1000000000000000000000000⟩ :=
  identify 411 0xedcbfa8956742310 0x5462013 (by decide +kernel)
theorem n06920 : Solved ⟨8,0x6042210c542a1907,0,0x0⟩ :=
  identify 785 0xdce98afb57641320 0x4510263 (by decide +kernel)
theorem n06918 : Solved ⟨7,0x42210c542a1907,1,0x1000001000000000000000000⟩ :=
  fork (s:=⟨7,0x42210c542a1907,1,0x1000001000000000000000000⟩) (includeChild 72 n06919 (includeChild 96 n06920 (noneLeft _))) (by decide +kernel)
theorem n06922 : Solved ⟨8,0x6048210c542a1907,0,0x0⟩ :=
  identify 786 0xdca9e8fb57641320 0x4150623 (by decide +kernel)
theorem n06921 : Solved ⟨7,0x48210c542a1907,1,0x1000000000000000000000000⟩ :=
  fork (s:=⟨7,0x48210c542a1907,1,0x1000000000000000000000000⟩) (includeChild 96 n06922 (noneLeft _)) (by decide +kernel)
theorem n06923 : Solved ⟨7,0x60210c542a1907,1,0x0⟩ :=
  fork (s:=⟨7,0x60210c542a1907,1,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n06902 : Solved ⟨6,0x210c542a1907,2,0x1000001060001001000000000⟩ :=
  fork (s:=⟨6,0x210c542a1907,2,0x1000001060001001000000000⟩) (includeChild 36 n06903 (includeChild 48 n06909 (includeChild 65 n06914 (includeChild 66 n06918 (includeChild 72 n06921 (includeChild 96 n06923 (noneLeft _))))))) (by decide +kernel)
theorem n06926 : Solved ⟨8,0x4130240c542a1907,0,0x1000001040000000000000000⟩ :=
  smaller 0x56742301 0x5612340 5 (by decide +kernel)
theorem n06927 : Solved ⟨8,0x4230240c542a1907,0,0x1000001000000000000000000⟩ :=
  identify 371 0xfe98dbac76543102 0x6053142 (by decide +kernel)
theorem n06928 : Solved ⟨8,0x4830240c542a1907,0,0x1000000000000000000000000⟩ :=
  identify 485 0xfe98badc76543012 0x6015432 (by decide +kernel)
theorem n06929 : Solved ⟨8,0x6030240c542a1907,0,0x0⟩ :=
  identify 489 0xfeba98cd74653021 0x6103452 (by decide +kernel)
theorem n06925 : Solved ⟨7,0x30240c542a1907,1,0x1000001060000000000000000⟩ :=
  fork (s:=⟨7,0x30240c542a1907,1,0x1000001060000000000000000⟩) (includeChild 65 n06926 (includeChild 66 n06927 (includeChild 72 n06928 (includeChild 96 n06929 (noneLeft _))))) (by decide +kernel)
theorem n06930 : Solved ⟨7,0x41240c542a1907,1,0x1000001040000000000000000⟩ :=
  smaller 0x5642301 0x5612340 5 (by decide +kernel)
theorem n06932 : Solved ⟨8,0x4842240c542a1907,0,0x1000000000000000000000000⟩ :=
  smaller 0x56742301 0x5612340 6 (by decide +kernel)
theorem n06933 : Solved ⟨8,0x6042240c542a1907,0,0x0⟩ :=
  identify 1042 0x98dcefab75641032 0x456132 (by decide +kernel)
theorem n06931 : Solved ⟨7,0x42240c542a1907,1,0x1000001000000000000000000⟩ :=
  fork (s:=⟨7,0x42240c542a1907,1,0x1000001000000000000000000⟩) (includeChild 72 n06932 (includeChild 96 n06933 (noneLeft _))) (by decide +kernel)
theorem n06935 : Solved ⟨8,0x6048240c542a1907,0,0x0⟩ :=
  identify 904 0xdcba98ef75641302 0x4105623 (by decide +kernel)
theorem n06934 : Solved ⟨7,0x48240c542a1907,1,0x1000000000000000000000000⟩ :=
  fork (s:=⟨7,0x48240c542a1907,1,0x1000000000000000000000000⟩) (includeChild 96 n06935 (noneLeft _)) (by decide +kernel)
theorem n06936 : Solved ⟨7,0x60240c542a1907,1,0x0⟩ :=
  fork (s:=⟨7,0x60240c542a1907,1,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n06924 : Solved ⟨6,0x240c542a1907,2,0x1000001060001000000000000⟩ :=
  fork (s:=⟨6,0x240c542a1907,2,0x1000001060001000000000000⟩) (includeChild 48 n06925 (includeChild 65 n06930 (includeChild 66 n06931 (includeChild 72 n06934 (includeChild 96 n06936 (noneLeft _)))))) (by decide +kernel)
theorem n06938 : Solved ⟨7,0x41300c542a1907,1,0x1000001040000000000000000⟩ :=
  smaller 0x5642301 0x5612340 5 (by decide +kernel)
theorem n06940 : Solved ⟨8,0x4842300c542a1907,0,0x1000000000000000000000000⟩ :=
  smaller 0x56742301 0x5612340 5 (by decide +kernel)
theorem n06941 : Solved ⟨8,0x6042300c542a1907,0,0x0⟩ :=
  identify 776 0x98fecabd76541032 0x653124 (by decide +kernel)
theorem n06939 : Solved ⟨7,0x42300c542a1907,1,0x1000001000000000000000000⟩ :=
  fork (s:=⟨7,0x42300c542a1907,1,0x1000001000000000000000000⟩) (includeChild 72 n06940 (includeChild 96 n06941 (noneLeft _))) (by decide +kernel)
theorem n06942 : Solved ⟨7,0x48300c542a1907,1,0x1000000000000000000000000⟩ :=
  smaller 0x5642301 0x5612340 5 (by decide +kernel)
theorem n06943 : Solved ⟨7,0x60300c542a1907,1,0x0⟩ :=
  fork (s:=⟨7,0x60300c542a1907,1,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n06937 : Solved ⟨6,0x300c542a1907,2,0x1000001060000000000000000⟩ :=
  fork (s:=⟨6,0x300c542a1907,2,0x1000001060000000000000000⟩) (includeChild 65 n06938 (includeChild 66 n06939 (includeChild 72 n06942 (includeChild 96 n06943 (noneLeft _))))) (by decide +kernel)
theorem n06944 : Solved ⟨6,0x410c542a1907,2,0x1000001040000000000000000⟩ :=
  smaller 0x542301 0x5612340 5 (by decide +kernel)
theorem n06945 : Solved ⟨6,0x420c542a1907,2,0x1000001000000000000000000⟩ :=
  smaller 0x542301 0x5612340 5 (by decide +kernel)
theorem n06946 : Solved ⟨6,0x480c542a1907,2,0x1000000000000000000000000⟩ :=
  smaller 0x542301 0x5612340 5 (by decide +kernel)
theorem n06947 : Solved ⟨6,0x600c542a1907,2,0x0⟩ :=
  fork (s:=⟨6,0x600c542a1907,2,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n06882 : Solved ⟨5,0xc542a1907,3,0x1000001060001001200040000⟩ :=
  fork (s:=⟨5,0xc542a1907,3,0x1000001060001001200040000⟩) (includeChild 18 n06883 (includeChild 33 n06902 (includeChild 36 n06924 (includeChild 48 n06937 (includeChild 65 n06944 (includeChild 66 n06945 (includeChild 72 n06946 (includeChild 96 n06947 (noneLeft _))))))))) (by decide +kernel)
theorem n06948 : Solved ⟨5,0x12542a1907,3,0x1000001060001001200000000⟩ :=
  smaller 0x42310 0x5634120 4 (by decide +kernel)
theorem n06952 : Solved ⟨8,0x41302421542a1907,0,0x1000001040000000000000000⟩ :=
  identify 828 0xfecb98ad75643210 0x6312450 (by decide +kernel)
theorem n06953 : Solved ⟨8,0x42302421542a1907,0,0x1000001000000000000000000⟩ :=
  identify 674 0xfecb89ad74563120 0x6301245 (by decide +kernel)
theorem n06954 : Solved ⟨8,0x48302421542a1907,0,0x1000000000000000000000000⟩ :=
  smaller 0x75643201 0x6521430 7 (by decide +kernel)
theorem n06955 : Solved ⟨8,0x60302421542a1907,0,0x0⟩ :=
  overfull 5 (by decide +kernel)
theorem n06951 : Solved ⟨7,0x302421542a1907,1,0x1000001060000000000000000⟩ :=
  fork (s:=⟨7,0x302421542a1907,1,0x1000001060000000000000000⟩) (includeChild 65 n06952 (includeChild 66 n06953 (includeChild 72 n06954 (includeChild 96 n06955 (noneLeft _))))) (by decide +kernel)
theorem n06957 : Solved ⟨8,0x42412421542a1907,0,0x1000001000000000000000000⟩ :=
  identify 1031 0xbadcf9e876541230 0x3462510 (by decide +kernel)
theorem n06958 : Solved ⟨8,0x48412421542a1907,0,0x1000000000000000000000000⟩ :=
  identify 800 0xdc98ebfa54761320 0x4153620 (by decide +kernel)
theorem n06959 : Solved ⟨8,0x60412421542a1907,0,0x0⟩ :=
  identify 905 0x98edcbfa67542013 0x1436205 (by decide +kernel)
theorem n06956 : Solved ⟨7,0x412421542a1907,1,0x1000001040000000000000000⟩ :=
  fork (s:=⟨7,0x412421542a1907,1,0x1000001040000000000000000⟩) (includeChild 66 n06957 (includeChild 72 n06958 (includeChild 96 n06959 (noneLeft _)))) (by decide +kernel)
theorem n06961 : Solved ⟨8,0x48422421542a1907,0,0x1000000000000000000000000⟩ :=
  identify 784 0xdce98fab45671320 0x4510623 (by decide +kernel)
theorem n06962 : Solved ⟨8,0x60422421542a1907,0,0x0⟩ :=
  identify 1045 0xcbedfa9867541230 0x3462105 (by decide +kernel)
theorem n06960 : Solved ⟨7,0x422421542a1907,1,0x1000001000000000000000000⟩ :=
  fork (s:=⟨7,0x422421542a1907,1,0x1000001000000000000000000⟩) (includeChild 72 n06961 (includeChild 96 n06962 (noneLeft _))) (by decide +kernel)
theorem n06964 : Solved ⟨8,0x60482421542a1907,0,0x0⟩ :=
  identify 793 0xa9edfc8b67452031 0x1463025 (by decide +kernel)
theorem n06963 : Solved ⟨7,0x482421542a1907,1,0x1000000000000000000000000⟩ :=
  fork (s:=⟨7,0x482421542a1907,1,0x1000000000000000000000000⟩) (includeChild 96 n06964 (noneLeft _)) (by decide +kernel)
theorem n06965 : Solved ⟨7,0x602421542a1907,1,0x0⟩ :=
  fork (s:=⟨7,0x602421542a1907,1,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n06950 : Solved ⟨6,0x2421542a1907,2,0x1000001060001000000000000⟩ :=
  fork (s:=⟨6,0x2421542a1907,2,0x1000001060001000000000000⟩) (includeChild 48 n06951 (includeChild 65 n06956 (includeChild 66 n06960 (includeChild 72 n06963 (includeChild 96 n06965 (noneLeft _)))))) (by decide +kernel)
theorem n06966 : Solved ⟨6,0x3021542a1907,2,0x1000001060000000000000000⟩ :=
  smaller 0x543201 0x6521430 5 (by decide +kernel)
theorem n06968 : Solved ⟨7,0x424121542a1907,1,0x1000001000000000000000000⟩ :=
  smaller 0x4652310 0x5634120 5 (by decide +kernel)
theorem n06969 : Solved ⟨7,0x484121542a1907,1,0x1000000000000000000000000⟩ :=
  smaller 0x4652310 0x5634120 5 (by decide +kernel)
theorem n06970 : Solved ⟨7,0x604121542a1907,1,0x0⟩ :=
  fork (s:=⟨7,0x604121542a1907,1,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n06967 : Solved ⟨6,0x4121542a1907,2,0x1000001040000000000000000⟩ :=
  fork (s:=⟨6,0x4121542a1907,2,0x1000001040000000000000000⟩) (includeChild 66 n06968 (includeChild 72 n06969 (includeChild 96 n06970 (noneLeft _)))) (by decide +kernel)
theorem n06973 : Solved ⟨8,0x60484221542a1907,0,0x0⟩ :=
  identify 1027 0xbaedfc9847653012 0x2453106 (by decide +kernel)
theorem n06972 : Solved ⟨7,0x484221542a1907,1,0x1000000000000000000000000⟩ :=
  fork (s:=⟨7,0x484221542a1907,1,0x1000000000000000000000000⟩) (includeChild 96 n06973 (noneLeft _)) (by decide +kernel)
theorem n06974 : Solved ⟨7,0x604221542a1907,1,0x0⟩ :=
  fork (s:=⟨7,0x604221542a1907,1,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n06971 : Solved ⟨6,0x4221542a1907,2,0x1000001000000000000000000⟩ :=
  fork (s:=⟨6,0x4221542a1907,2,0x1000001000000000000000000⟩) (includeChild 72 n06972 (includeChild 96 n06974 (noneLeft _))) (by decide +kernel)
theorem n06975 : Solved ⟨6,0x4821542a1907,2,0x1000000000000000000000000⟩ :=
  smaller 0x543201 0x6521430 5 (by decide +kernel)
theorem n06976 : Solved ⟨6,0x6021542a1907,2,0x0⟩ :=
  fork (s:=⟨6,0x6021542a1907,2,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n06949 : Solved ⟨5,0x21542a1907,3,0x1000001060001001000000000⟩ :=
  fork (s:=⟨5,0x21542a1907,3,0x1000001060001001000000000⟩) (includeChild 36 n06950 (includeChild 48 n06966 (includeChild 65 n06967 (includeChild 66 n06971 (includeChild 72 n06975 (includeChild 96 n06976 (noneLeft _))))))) (by decide +kernel)
theorem n06979 : Solved ⟨7,0x413024542a1907,1,0x1000001040000000000000000⟩ :=
  smaller 0x5462310 0x5634120 4 (by decide +kernel)
theorem n06981 : Solved ⟨8,0x48423024542a1907,0,0x1000000000000000000000000⟩ :=
  identify 759 0x98efdbac54671023 0x564213 (by decide +kernel)
theorem n06982 : Solved ⟨8,0x60423024542a1907,0,0x0⟩ :=
  identify 1044 0xdc98fbae67451203 0x3062145 (by decide +kernel)
theorem n06980 : Solved ⟨7,0x423024542a1907,1,0x1000001000000000000000000⟩ :=
  fork (s:=⟨7,0x423024542a1907,1,0x1000001000000000000000000⟩) (includeChild 72 n06981 (includeChild 96 n06982 (noneLeft _))) (by decide +kernel)
theorem n06983 : Solved ⟨7,0x483024542a1907,1,0x1000000000000000000000000⟩ :=
  smaller 0x6453201 0x6521430 6 (by decide +kernel)
theorem n06984 : Solved ⟨7,0x603024542a1907,1,0x0⟩ :=
  fork (s:=⟨7,0x603024542a1907,1,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n06978 : Solved ⟨6,0x3024542a1907,2,0x1000001060000000000000000⟩ :=
  fork (s:=⟨6,0x3024542a1907,2,0x1000001060000000000000000⟩) (includeChild 65 n06979 (includeChild 66 n06980 (includeChild 72 n06983 (includeChild 96 n06984 (noneLeft _))))) (by decide +kernel)
theorem n06985 : Solved ⟨6,0x4124542a1907,2,0x1000001040000000000000000⟩ :=
  smaller 0x452310 0x5634120 4 (by decide +kernel)
theorem n06987 : Solved ⟨7,0x484224542a1907,1,0x1000000000000000000000000⟩ :=
  smaller 0x4652310 0x5634120 5 (by decide +kernel)
theorem n06988 : Solved ⟨7,0x604224542a1907,1,0x0⟩ :=
  fork (s:=⟨7,0x604224542a1907,1,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n06986 : Solved ⟨6,0x4224542a1907,2,0x1000001000000000000000000⟩ :=
  fork (s:=⟨6,0x4224542a1907,2,0x1000001000000000000000000⟩) (includeChild 72 n06987 (includeChild 96 n06988 (noneLeft _))) (by decide +kernel)
theorem n06990 : Solved ⟨7,0x604824542a1907,1,0x0⟩ :=
  fork (s:=⟨7,0x604824542a1907,1,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n06989 : Solved ⟨6,0x4824542a1907,2,0x1000000000000000000000000⟩ :=
  fork (s:=⟨6,0x4824542a1907,2,0x1000000000000000000000000⟩) (includeChild 96 n06990 (noneLeft _)) (by decide +kernel)
theorem n06991 : Solved ⟨6,0x6024542a1907,2,0x0⟩ :=
  fork (s:=⟨6,0x6024542a1907,2,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n06977 : Solved ⟨5,0x24542a1907,3,0x1000001060001000000000000⟩ :=
  fork (s:=⟨5,0x24542a1907,3,0x1000001060001000000000000⟩) (includeChild 48 n06978 (includeChild 65 n06985 (includeChild 66 n06986 (includeChild 72 n06989 (includeChild 96 n06991 (noneLeft _)))))) (by decide +kernel)
theorem n06992 : Solved ⟨5,0x30542a1907,3,0x1000001060000000000000000⟩ :=
  smaller 0x43201 0x6521430 4 (by decide +kernel)
theorem n06993 : Solved ⟨5,0x41542a1907,3,0x1000001040000000000000000⟩ :=
  smaller 0x42310 0x5634120 4 (by decide +kernel)
theorem n06994 : Solved ⟨5,0x42542a1907,3,0x1000001000000000000000000⟩ :=
  smaller 0x42310 0x5634120 4 (by decide +kernel)
theorem n06995 : Solved ⟨5,0x48542a1907,3,0x1000000000000000000000000⟩ :=
  smaller 0x42310 0x5634120 4 (by decide +kernel)
theorem n06996 : Solved ⟨5,0x60542a1907,3,0x0⟩ :=
  fork (s:=⟨5,0x60542a1907,3,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n06997 : Solved ⟨5,0x61542a1907,2,0x1040001001000041000⟩ :=
  smaller 0x34120 0x6453201 3 (by decide +kernel)
theorem n06881 : Solved ⟨4,0x542a1907,4,0x3000001060001001200041000⟩ :=
  fork (s:=⟨4,0x542a1907,4,0x3000001060001001200041000⟩) (includeChild 12 n06882 (includeChild 18 n06948 (includeChild 33 n06949 (includeChild 36 n06977 (includeChild 48 n06992 (includeChild 65 n06993 (includeChild 66 n06994 (includeChild 72 n06995 (includeChild 96 n06996 (includeChild 97 n06997 (noneLeft _))))))))))) (by decide +kernel)
theorem n06998 : Solved ⟨4,0x602a1907,5,0x0⟩ :=
  smaller 0x3120 0x6453201 3 (by decide +kernel)
theorem n06999 : Solved ⟨4,0x612a1907,4,0x101140001001000141000⟩ :=
  smaller 0x3120 0x6453201 3 (by decide +kernel)
theorem n07000 : Solved ⟨4,0x642a1907,4,0x101060001000200141000⟩ :=
  smaller 0x3120 0x6453201 3 (by decide +kernel)
theorem n07001 : Solved ⟨4,0x702a1907,4,0x1160000001200141000⟩ :=
  smaller 0x3201 0x6521430 3 (by decide +kernel)
theorem n07002 : Solved ⟨3,0x2c1907,6,0x10007001505160005000600140400⟩ :=
  smaller 0x210 0x6543120 2 (by decide +kernel)
theorem n07003 : Solved ⟨3,0x301907,7,0x1000101160000000000000000⟩ :=
  smaller 0x210 0x6534210 2 (by decide +kernel)
theorem n07004 : Solved ⟨3,0x321907,6,0x113001115160000011200101400⟩ :=
  smaller 0x210 0x6534210 2 (by decide +kernel)
theorem n07005 : Solved ⟨3,0x341907,6,0x107000515160000010600041400⟩ :=
  smaller 0x210 0x6534210 2 (by decide +kernel)
theorem n07006 : Solved ⟨3,0x411907,7,0x1000101140000000000000000⟩ :=
  smaller 0x210 0x5643210 2 (by decide +kernel)
theorem n07007 : Solved ⟨3,0x421907,7,0x1000101100000000000000000⟩ :=
  smaller 0x210 0x5643210 2 (by decide +kernel)
theorem n07008 : Solved ⟨3,0x441907,7,0x1000101000000000000000000⟩ :=
  smaller 0x210 0x5643210 2 (by decide +kernel)
theorem n07009 : Solved ⟨3,0x481907,7,0x1000100000000000000000000⟩ :=
  smaller 0x210 0x5643210 2 (by decide +kernel)
theorem n07010 : Solved ⟨3,0x4a1907,6,0x10013001100120001011600141000⟩ :=
  smaller 0x210 0x5643210 2 (by decide +kernel)
theorem n07011 : Solved ⟨3,0x4c1907,6,0x10007000500060001011600140400⟩ :=
  smaller 0x210 0x5643210 2 (by decide +kernel)
theorem n07012 : Solved ⟨3,0x501907,7,0x1000000000000000000000000⟩ :=
  smaller 0x210 0x5643210 2 (by decide +kernel)
theorem n07013 : Solved ⟨3,0x521907,6,0x113000001120001011600101400⟩ :=
  smaller 0x210 0x5643210 2 (by decide +kernel)
theorem n07014 : Solved ⟨3,0x541907,6,0x107000001060001011600041400⟩ :=
  smaller 0x210 0x5643210 2 (by decide +kernel)
theorem n07015 : Solved ⟨3,0x601907,7,0x0⟩ :=
  fork (s:=⟨3,0x601907,7,0x0⟩) (noneLeft _) (by decide +kernel)
end Prism.Frontier
end
