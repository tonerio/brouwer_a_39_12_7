module

public import ConstantWeight.Reduction

/-! # Support prefixes, part 3 -/

@[expose] public section
set_option Elab.async false

section
set_option genInjectivity false
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 16384
namespace Prism.Frontier
theorem n07022 : Solved ⟨9,0x242214120c0a611907,0,0x101140001010000000000⟩ :=
  identify 809 0xfedbac9563478210 0x6435012 (by decide +kernel)
theorem n07023 : Solved ⟨9,0x282214120c0a611907,0,0x101140001000000000000⟩ :=
  identify 807 0xfedbac9654783210 0x6425013 (by decide +kernel)
theorem n07024 : Solved ⟨9,0x302214120c0a611907,0,0x101140000000000000000⟩ :=
  smaller 0x874365210 0x6534210 8 (by decide +kernel)
theorem n07025 : Solved ⟨9,0x422214120c0a611907,0,0x101100000000000000000⟩ :=
  overfull 1 (by decide +kernel)
theorem n07026 : Solved ⟨9,0x442214120c0a611907,0,0x101000000000000000000⟩ :=
  identify 1063 0xfedcba9875634210 0x6543012 (by decide +kernel)
theorem n07027 : Solved ⟨9,0x482214120c0a611907,0,0x100000000000000000000⟩ :=
  identify 1062 0xfedcba9876543210 0x6542013 (by decide +kernel)
theorem n07028 : Solved ⟨9,0x502214120c0a611907,0,0x0⟩ :=
  smaller 0x874365210 0x6534210 8 (by decide +kernel)
theorem n07021 : Solved ⟨8,0x2214120c0a611907,1,0x101140001011000000000⟩ :=
  fork (s:=⟨8,0x2214120c0a611907,1,0x101140001011000000000⟩) (includeChild 36 n07022 (includeChild 40 n07023 (includeChild 48 n07024 (includeChild 66 n07025 (includeChild 68 n07026 (includeChild 72 n07027 (includeChild 80 n07028 (noneLeft _)))))))) (by decide +kernel)
theorem n07029 : Solved ⟨8,0x2414120c0a611907,1,0x101140001010000000000⟩ :=
  smaller 0x75634210 0x6543120 7 (by decide +kernel)
theorem n07030 : Solved ⟨8,0x2814120c0a611907,1,0x101140001000000000000⟩ :=
  smaller 0x76453201 0x6521430 7 (by decide +kernel)
theorem n07031 : Solved ⟨8,0x3014120c0a611907,1,0x101140000000000000000⟩ :=
  smaller 0x74365210 0x6534210 7 (by decide +kernel)
theorem n07032 : Solved ⟨8,0x4214120c0a611907,1,0x101100000000000000000⟩ :=
  smaller 0x76543210 0x5643210 7 (by decide +kernel)
theorem n07033 : Solved ⟨8,0x4414120c0a611907,1,0x101000000000000000000⟩ :=
  smaller 0x76543210 0x5643210 7 (by decide +kernel)
theorem n07034 : Solved ⟨8,0x4814120c0a611907,1,0x100000000000000000000⟩ :=
  smaller 0x76543210 0x5643210 7 (by decide +kernel)
theorem n07035 : Solved ⟨8,0x5014120c0a611907,1,0x0⟩ :=
  smaller 0x76543210 0x5643210 7 (by decide +kernel)
theorem n07020 : Solved ⟨7,0x14120c0a611907,2,0x101140001011400000000⟩ :=
  fork (s:=⟨7,0x14120c0a611907,2,0x101140001011400000000⟩) (includeChild 34 n07021 (includeChild 36 n07029 (includeChild 40 n07030 (includeChild 48 n07031 (includeChild 66 n07032 (includeChild 68 n07033 (includeChild 72 n07034 (includeChild 80 n07035 (noneLeft _))))))))) (by decide +kernel)
theorem n07038 : Solved ⟨9,0x282422120c0a611907,0,0x101140001000000000000⟩ :=
  identify 693 0xfedcba9547368210 0x6420135 (by decide +kernel)
theorem n07039 : Solved ⟨9,0x302422120c0a611907,0,0x101140000000000000000⟩ :=
  identify 417 0xfedacb9475836201 0x6243015 (by decide +kernel)
theorem n07040 : Solved ⟨9,0x422422120c0a611907,0,0x101100000000000000000⟩ :=
  overfull 1 (by decide +kernel)
theorem n07041 : Solved ⟨9,0x442422120c0a611907,0,0x101000000000000000000⟩ :=
  identify 830 0xfecbad9853467210 0x6435012 (by decide +kernel)
theorem n07042 : Solved ⟨9,0x482422120c0a611907,0,0x100000000000000000000⟩ :=
  identify 466 0xcbfead9587463120 0x4625013 (by decide +kernel)
theorem n07043 : Solved ⟨9,0x502422120c0a611907,0,0x0⟩ :=
  identify 664 0xfeabcd9847356201 0x6234501 (by decide +kernel)
theorem n07037 : Solved ⟨8,0x2422120c0a611907,1,0x101140001010000000000⟩ :=
  fork (s:=⟨8,0x2422120c0a611907,1,0x101140001010000000000⟩) (includeChild 40 n07038 (includeChild 48 n07039 (includeChild 66 n07040 (includeChild 68 n07041 (includeChild 72 n07042 (includeChild 80 n07043 (noneLeft _))))))) (by decide +kernel)
theorem n07045 : Solved ⟨9,0x302822120c0a611907,0,0x101140000000000000000⟩ :=
  smaller 0x687453201 0x6521430 7 (by decide +kernel)
theorem n07046 : Solved ⟨9,0x422822120c0a611907,0,0x101100000000000000000⟩ :=
  overfull 1 (by decide +kernel)
theorem n07047 : Solved ⟨9,0x442822120c0a611907,0,0x101000000000000000000⟩ :=
  identify 483 0xcbfead9584673120 0x4625013 (by decide +kernel)
theorem n07048 : Solved ⟨9,0x482822120c0a611907,0,0x100000000000000000000⟩ :=
  overfull 3 (by decide +kernel)
theorem n07049 : Solved ⟨9,0x502822120c0a611907,0,0x0⟩ :=
  smaller 0x867453201 0x6521430 8 (by decide +kernel)
theorem n07044 : Solved ⟨8,0x2822120c0a611907,1,0x101140001000000000000⟩ :=
  fork (s:=⟨8,0x2822120c0a611907,1,0x101140001000000000000⟩) (includeChild 48 n07045 (includeChild 66 n07046 (includeChild 68 n07047 (includeChild 72 n07048 (includeChild 80 n07049 (noneLeft _)))))) (by decide +kernel)
theorem n07051 : Solved ⟨9,0x423022120c0a611907,0,0x101100000000000000000⟩ :=
  overfull 1 (by decide +kernel)
theorem n07052 : Solved ⟨9,0x443022120c0a611907,0,0x101000000000000000000⟩ :=
  identify 667 0xfecbad9875436210 0x6432501 (by decide +kernel)
theorem n07053 : Solved ⟨9,0x483022120c0a611907,0,0x100000000000000000000⟩ :=
  identify 468 0xbafecd9487563021 0x2645031 (by decide +kernel)
theorem n07054 : Solved ⟨9,0x503022120c0a611907,0,0x0⟩ :=
  identify 648 0xbafedc9487635021 0x2653041 (by decide +kernel)
theorem n07050 : Solved ⟨8,0x3022120c0a611907,1,0x101140000000000000000⟩ :=
  fork (s:=⟨8,0x3022120c0a611907,1,0x101140000000000000000⟩) (includeChild 66 n07051 (includeChild 68 n07052 (includeChild 72 n07053 (includeChild 80 n07054 (noneLeft _))))) (by decide +kernel)
theorem n07055 : Solved ⟨8,0x4222120c0a611907,1,0x101100000000000000000⟩ :=
  overfull 1 (by decide +kernel)
theorem n07057 : Solved ⟨9,0x484422120c0a611907,0,0x100000000000000000000⟩ :=
  smaller 0x678453201 0x5621430 7 (by decide +kernel)
theorem n07058 : Solved ⟨9,0x504422120c0a611907,0,0x0⟩ :=
  identify 509 0xedacbf9647853201 0x5243601 (by decide +kernel)
theorem n07056 : Solved ⟨8,0x4422120c0a611907,1,0x101000000000000000000⟩ :=
  fork (s:=⟨8,0x4422120c0a611907,1,0x101000000000000000000⟩) (includeChild 72 n07057 (includeChild 80 n07058 (noneLeft _))) (by decide +kernel)
theorem n07060 : Solved ⟨9,0x504822120c0a611907,0,0x0⟩ :=
  smaller 0x687453201 0x5621430 7 (by decide +kernel)
theorem n07059 : Solved ⟨8,0x4822120c0a611907,1,0x100000000000000000000⟩ :=
  fork (s:=⟨8,0x4822120c0a611907,1,0x100000000000000000000⟩) (includeChild 80 n07060 (noneLeft _)) (by decide +kernel)
theorem n07061 : Solved ⟨8,0x5022120c0a611907,1,0x0⟩ :=
  fork (s:=⟨8,0x5022120c0a611907,1,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n07036 : Solved ⟨7,0x22120c0a611907,2,0x101140001011000000000⟩ :=
  fork (s:=⟨7,0x22120c0a611907,2,0x101140001011000000000⟩) (includeChild 36 n07037 (includeChild 40 n07044 (includeChild 48 n07050 (includeChild 66 n07055 (includeChild 68 n07056 (includeChild 72 n07059 (includeChild 80 n07061 (noneLeft _)))))))) (by decide +kernel)
theorem n07063 : Solved ⟨8,0x2824120c0a611907,1,0x101140001000000000000⟩ :=
  smaller 0x67453201 0x6521430 6 (by decide +kernel)
theorem n07065 : Solved ⟨9,0x423024120c0a611907,0,0x101100000000000000000⟩ :=
  smaller 0x768543210 0x5643210 6 (by decide +kernel)
theorem n07066 : Solved ⟨9,0x443024120c0a611907,0,0x101000000000000000000⟩ :=
  identify 519 0xfeabcd9835476201 0x6134502 (by decide +kernel)
theorem n07067 : Solved ⟨9,0x483024120c0a611907,0,0x100000000000000000000⟩ :=
  smaller 0x867453201 0x6521430 8 (by decide +kernel)
theorem n07068 : Solved ⟨9,0x503024120c0a611907,0,0x0⟩ :=
  smaller 0x867453201 0x6521430 8 (by decide +kernel)
theorem n07064 : Solved ⟨8,0x3024120c0a611907,1,0x101140000000000000000⟩ :=
  fork (s:=⟨8,0x3024120c0a611907,1,0x101140000000000000000⟩) (includeChild 66 n07065 (includeChild 68 n07066 (includeChild 72 n07067 (includeChild 80 n07068 (noneLeft _))))) (by decide +kernel)
theorem n07069 : Solved ⟨8,0x4224120c0a611907,1,0x101100000000000000000⟩ :=
  smaller 0x67543210 0x5643210 6 (by decide +kernel)
theorem n07071 : Solved ⟨9,0x484424120c0a611907,0,0x100000000000000000000⟩ :=
  smaller 0x687543210 0x5643210 7 (by decide +kernel)
theorem n07072 : Solved ⟨9,0x504424120c0a611907,0,0x0⟩ :=
  smaller 0x687543210 0x5643210 7 (by decide +kernel)
theorem n07070 : Solved ⟨8,0x4424120c0a611907,1,0x101000000000000000000⟩ :=
  fork (s:=⟨8,0x4424120c0a611907,1,0x101000000000000000000⟩) (includeChild 72 n07071 (includeChild 80 n07072 (noneLeft _))) (by decide +kernel)
theorem n07073 : Solved ⟨8,0x4824120c0a611907,1,0x100000000000000000000⟩ :=
  smaller 0x67453201 0x5621430 6 (by decide +kernel)
theorem n07074 : Solved ⟨8,0x5024120c0a611907,1,0x0⟩ :=
  fork (s:=⟨8,0x5024120c0a611907,1,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n07062 : Solved ⟨7,0x24120c0a611907,2,0x101140001010000000000⟩ :=
  fork (s:=⟨7,0x24120c0a611907,2,0x101140001010000000000⟩) (includeChild 40 n07063 (includeChild 48 n07064 (includeChild 66 n07069 (includeChild 68 n07070 (includeChild 72 n07073 (includeChild 80 n07074 (noneLeft _))))))) (by decide +kernel)
theorem n07075 : Solved ⟨7,0x28120c0a611907,2,0x101140001000000000000⟩ :=
  smaller 0x6453201 0x6521430 6 (by decide +kernel)
theorem n07076 : Solved ⟨7,0x30120c0a611907,2,0x101140000000000000000⟩ :=
  smaller 0x6453201 0x6521430 6 (by decide +kernel)
theorem n07077 : Solved ⟨7,0x42120c0a611907,2,0x101100000000000000000⟩ :=
  smaller 0x6543210 0x5643210 6 (by decide +kernel)
theorem n07078 : Solved ⟨7,0x44120c0a611907,2,0x101000000000000000000⟩ :=
  smaller 0x6543210 0x5643210 6 (by decide +kernel)
theorem n07079 : Solved ⟨7,0x48120c0a611907,2,0x100000000000000000000⟩ :=
  smaller 0x6543210 0x5643210 6 (by decide +kernel)
theorem n07080 : Solved ⟨7,0x50120c0a611907,2,0x0⟩ :=
  smaller 0x6543210 0x5643210 6 (by decide +kernel)
theorem n07019 : Solved ⟨6,0x120c0a611907,3,0x101140001011400100000⟩ :=
  fork (s:=⟨6,0x120c0a611907,3,0x101140001011400100000⟩) (includeChild 20 n07020 (includeChild 34 n07036 (includeChild 36 n07062 (includeChild 40 n07075 (includeChild 48 n07076 (includeChild 66 n07077 (includeChild 68 n07078 (includeChild 72 n07079 (includeChild 80 n07080 (noneLeft _)))))))))) (by decide +kernel)
theorem n07081 : Solved ⟨6,0x140c0a611907,3,0x101140001011400000000⟩ :=
  smaller 0x534210 0x6543120 5 (by decide +kernel)
theorem n07085 : Solved ⟨9,0x302824220c0a611907,0,0x101140000000000000000⟩ :=
  overfull 5 (by decide +kernel)
theorem n07086 : Solved ⟨9,0x422824220c0a611907,0,0x101100000000000000000⟩ :=
  smaller 0x743865120 0x4365210 5 (by decide +kernel)
theorem n07087 : Solved ⟨9,0x442824220c0a611907,0,0x101000000000000000000⟩ :=
  smaller 0x743865120 0x4365210 5 (by decide +kernel)
theorem n07088 : Solved ⟨9,0x482824220c0a611907,0,0x100000000000000000000⟩ :=
  overfull 3 (by decide +kernel)
theorem n07089 : Solved ⟨9,0x502824220c0a611907,0,0x0⟩ :=
  identify 961 0xfedcba9846357210 0x6421035 (by decide +kernel)
theorem n07084 : Solved ⟨8,0x2824220c0a611907,1,0x101140001000000000000⟩ :=
  fork (s:=⟨8,0x2824220c0a611907,1,0x101140001000000000000⟩) (includeChild 48 n07085 (includeChild 66 n07086 (includeChild 68 n07087 (includeChild 72 n07088 (includeChild 80 n07089 (noneLeft _)))))) (by decide +kernel)
theorem n07091 : Solved ⟨9,0x423024220c0a611907,0,0x101100000000000000000⟩ :=
  smaller 0x743865120 0x4365210 5 (by decide +kernel)
theorem n07092 : Solved ⟨9,0x443024220c0a611907,0,0x101000000000000000000⟩ :=
  smaller 0x743865120 0x4365210 5 (by decide +kernel)
theorem n07093 : Solved ⟨9,0x483024220c0a611907,0,0x100000000000000000000⟩ :=
  identify 432 0xfedcba9874635210 0x6421035 (by decide +kernel)
theorem n07094 : Solved ⟨9,0x503024220c0a611907,0,0x0⟩ :=
  identify 383 0xfecbad9843657210 0x6321405 (by decide +kernel)
theorem n07090 : Solved ⟨8,0x3024220c0a611907,1,0x101140000000000000000⟩ :=
  fork (s:=⟨8,0x3024220c0a611907,1,0x101140000000000000000⟩) (includeChild 66 n07091 (includeChild 68 n07092 (includeChild 72 n07093 (includeChild 80 n07094 (noneLeft _))))) (by decide +kernel)
theorem n07095 : Solved ⟨8,0x4224220c0a611907,1,0x101100000000000000000⟩ :=
  smaller 0x43765120 0x4365210 5 (by decide +kernel)
theorem n07096 : Solved ⟨8,0x4424220c0a611907,1,0x101000000000000000000⟩ :=
  smaller 0x43765120 0x4365210 5 (by decide +kernel)
theorem n07097 : Solved ⟨8,0x4824220c0a611907,1,0x100000000000000000000⟩ :=
  smaller 0x74365120 0x4365210 7 (by decide +kernel)
theorem n07098 : Solved ⟨8,0x5024220c0a611907,1,0x0⟩ :=
  fork (s:=⟨8,0x5024220c0a611907,1,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n07083 : Solved ⟨7,0x24220c0a611907,2,0x101140001010000000000⟩ :=
  fork (s:=⟨7,0x24220c0a611907,2,0x101140001010000000000⟩) (includeChild 40 n07084 (includeChild 48 n07090 (includeChild 66 n07095 (includeChild 68 n07096 (includeChild 72 n07097 (includeChild 80 n07098 (noneLeft _))))))) (by decide +kernel)
theorem n07101 : Solved ⟨9,0x423028220c0a611907,0,0x101100000000000000000⟩ :=
  identify 719 0xfebadc9847365201 0x6240315 (by decide +kernel)
theorem n07102 : Solved ⟨9,0x443028220c0a611907,0,0x101000000000000000000⟩ :=
  identify 449 0xdcfeab9785346120 0x4612053 (by decide +kernel)
theorem n07103 : Solved ⟨9,0x483028220c0a611907,0,0x100000000000000000000⟩ :=
  overfull 3 (by decide +kernel)
theorem n07104 : Solved ⟨9,0x503028220c0a611907,0,0x0⟩ :=
  smaller 0x435687012 0x2134650 5 (by decide +kernel)
theorem n07100 : Solved ⟨8,0x3028220c0a611907,1,0x101140000000000000000⟩ :=
  fork (s:=⟨8,0x3028220c0a611907,1,0x101140000000000000000⟩) (includeChild 66 n07101 (includeChild 68 n07102 (includeChild 72 n07103 (includeChild 80 n07104 (noneLeft _))))) (by decide +kernel)
theorem n07105 : Solved ⟨8,0x4228220c0a611907,1,0x101100000000000000000⟩ :=
  smaller 0x43675102 0x4321650 7 (by decide +kernel)
theorem n07107 : Solved ⟨9,0x484428220c0a611907,0,0x100000000000000000000⟩ :=
  overfull 3 (by decide +kernel)
theorem n07108 : Solved ⟨9,0x504428220c0a611907,0,0x0⟩ :=
  identify 356 0xdcebaf9856743120 0x4521603 (by decide +kernel)
theorem n07106 : Solved ⟨8,0x4428220c0a611907,1,0x101000000000000000000⟩ :=
  fork (s:=⟨8,0x4428220c0a611907,1,0x101000000000000000000⟩) (includeChild 72 n07107 (includeChild 80 n07108 (noneLeft _))) (by decide +kernel)
theorem n07109 : Solved ⟨8,0x4828220c0a611907,1,0x100000000000000000000⟩ :=
  overfull 3 (by decide +kernel)
theorem n07110 : Solved ⟨8,0x5028220c0a611907,1,0x0⟩ :=
  fork (s:=⟨8,0x5028220c0a611907,1,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n07099 : Solved ⟨7,0x28220c0a611907,2,0x101140001000000000000⟩ :=
  fork (s:=⟨7,0x28220c0a611907,2,0x101140001000000000000⟩) (includeChild 48 n07100 (includeChild 66 n07105 (includeChild 68 n07106 (includeChild 72 n07109 (includeChild 80 n07110 (noneLeft _)))))) (by decide +kernel)
theorem n07113 : Solved ⟨9,0x444230220c0a611907,0,0x101000000000000000000⟩ :=
  smaller 0x658743210 0x5643210 6 (by decide +kernel)
theorem n07114 : Solved ⟨9,0x484230220c0a611907,0,0x100000000000000000000⟩ :=
  smaller 0x658743210 0x5643210 6 (by decide +kernel)
theorem n07115 : Solved ⟨9,0x504230220c0a611907,0,0x0⟩ :=
  smaller 0x436857102 0x3421560 6 (by decide +kernel)
theorem n07112 : Solved ⟨8,0x4230220c0a611907,1,0x101100000000000000000⟩ :=
  fork (s:=⟨8,0x4230220c0a611907,1,0x101100000000000000000⟩) (includeChild 68 n07113 (includeChild 72 n07114 (includeChild 80 n07115 (noneLeft _)))) (by decide +kernel)
theorem n07117 : Solved ⟨9,0x484430220c0a611907,0,0x100000000000000000000⟩ :=
  smaller 0x658734210 0x5643120 6 (by decide +kernel)
theorem n07118 : Solved ⟨9,0x504430220c0a611907,0,0x0⟩ :=
  identify 616 0xbedcfa9476583021 0x2543610 (by decide +kernel)
theorem n07116 : Solved ⟨8,0x4430220c0a611907,1,0x101000000000000000000⟩ :=
  fork (s:=⟨8,0x4430220c0a611907,1,0x101000000000000000000⟩) (includeChild 72 n07117 (includeChild 80 n07118 (noneLeft _))) (by decide +kernel)
theorem n07120 : Solved ⟨9,0x504830220c0a611907,0,0x0⟩ :=
  smaller 0x435786012 0x2134650 5 (by decide +kernel)
theorem n07119 : Solved ⟨8,0x4830220c0a611907,1,0x100000000000000000000⟩ :=
  fork (s:=⟨8,0x4830220c0a611907,1,0x100000000000000000000⟩) (includeChild 80 n07120 (noneLeft _)) (by decide +kernel)
theorem n07121 : Solved ⟨8,0x5030220c0a611907,1,0x0⟩ :=
  fork (s:=⟨8,0x5030220c0a611907,1,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n07111 : Solved ⟨7,0x30220c0a611907,2,0x101140000000000000000⟩ :=
  fork (s:=⟨7,0x30220c0a611907,2,0x101140000000000000000⟩) (includeChild 66 n07112 (includeChild 68 n07116 (includeChild 72 n07119 (includeChild 80 n07121 (noneLeft _))))) (by decide +kernel)
theorem n07123 : Solved ⟨8,0x4442220c0a611907,1,0x101000000000000000000⟩ :=
  smaller 0x57643210 0x5643210 6 (by decide +kernel)
theorem n07124 : Solved ⟨8,0x4842220c0a611907,1,0x100000000000000000000⟩ :=
  smaller 0x57643210 0x5643210 6 (by decide +kernel)
theorem n07125 : Solved ⟨8,0x5042220c0a611907,1,0x0⟩ :=
  smaller 0x57643210 0x5643210 6 (by decide +kernel)
theorem n07122 : Solved ⟨7,0x42220c0a611907,2,0x101100000000000000000⟩ :=
  fork (s:=⟨7,0x42220c0a611907,2,0x101100000000000000000⟩) (includeChild 68 n07123 (includeChild 72 n07124 (includeChild 80 n07125 (noneLeft _)))) (by decide +kernel)
theorem n07127 : Solved ⟨8,0x4844220c0a611907,1,0x100000000000000000000⟩ :=
  smaller 0x57634210 0x5643120 6 (by decide +kernel)
theorem n07128 : Solved ⟨8,0x5044220c0a611907,1,0x0⟩ :=
  smaller 0x57634210 0x5643120 6 (by decide +kernel)
theorem n07126 : Solved ⟨7,0x44220c0a611907,2,0x101000000000000000000⟩ :=
  fork (s:=⟨7,0x44220c0a611907,2,0x101000000000000000000⟩) (includeChild 72 n07127 (includeChild 80 n07128 (noneLeft _))) (by decide +kernel)
theorem n07130 : Solved ⟨8,0x5048220c0a611907,1,0x0⟩ :=
  smaller 0x45376021 0x2156430 6 (by decide +kernel)
theorem n07129 : Solved ⟨7,0x48220c0a611907,2,0x100000000000000000000⟩ :=
  fork (s:=⟨7,0x48220c0a611907,2,0x100000000000000000000⟩) (includeChild 80 n07130 (noneLeft _)) (by decide +kernel)
theorem n07131 : Solved ⟨7,0x50220c0a611907,2,0x0⟩ :=
  fork (s:=⟨7,0x50220c0a611907,2,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n07082 : Solved ⟨6,0x220c0a611907,3,0x101140001011000000000⟩ :=
  fork (s:=⟨6,0x220c0a611907,3,0x101140001011000000000⟩) (includeChild 36 n07083 (includeChild 40 n07099 (includeChild 48 n07111 (includeChild 66 n07122 (includeChild 68 n07126 (includeChild 72 n07129 (includeChild 80 n07131 (noneLeft _)))))))) (by decide +kernel)
theorem n07132 : Solved ⟨6,0x240c0a611907,3,0x101140001010000000000⟩ :=
  smaller 0x534210 0x6543120 5 (by decide +kernel)
theorem n07134 : Solved ⟨7,0x30280c0a611907,2,0x101140000000000000000⟩ :=
  smaller 0x4365021 0x2165430 5 (by decide +kernel)
theorem n07135 : Solved ⟨7,0x42280c0a611907,2,0x101100000000000000000⟩ :=
  smaller 0x5643210 0x5643210 5 (by decide +kernel)
theorem n07136 : Solved ⟨7,0x44280c0a611907,2,0x101000000000000000000⟩ :=
  smaller 0x5643210 0x5643210 5 (by decide +kernel)
theorem n07137 : Solved ⟨7,0x48280c0a611907,2,0x100000000000000000000⟩ :=
  overfull 3 (by decide +kernel)
theorem n07138 : Solved ⟨7,0x50280c0a611907,2,0x0⟩ :=
  fork (s:=⟨7,0x50280c0a611907,2,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n07133 : Solved ⟨6,0x280c0a611907,3,0x101140001000000000000⟩ :=
  fork (s:=⟨6,0x280c0a611907,3,0x101140001000000000000⟩) (includeChild 48 n07134 (includeChild 66 n07135 (includeChild 68 n07136 (includeChild 72 n07137 (includeChild 80 n07138 (noneLeft _)))))) (by decide +kernel)
theorem n07140 : Solved ⟨7,0x42300c0a611907,2,0x101100000000000000000⟩ :=
  smaller 0x5643210 0x5643210 5 (by decide +kernel)
theorem n07141 : Solved ⟨7,0x44300c0a611907,2,0x101000000000000000000⟩ :=
  smaller 0x5643210 0x5643210 5 (by decide +kernel)
theorem n07142 : Solved ⟨7,0x48300c0a611907,2,0x100000000000000000000⟩ :=
  smaller 0x5643210 0x5643210 5 (by decide +kernel)
theorem n07143 : Solved ⟨7,0x50300c0a611907,2,0x0⟩ :=
  fork (s:=⟨7,0x50300c0a611907,2,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n07139 : Solved ⟨6,0x300c0a611907,3,0x101140000000000000000⟩ :=
  fork (s:=⟨6,0x300c0a611907,3,0x101140000000000000000⟩) (includeChild 66 n07140 (includeChild 68 n07141 (includeChild 72 n07142 (includeChild 80 n07143 (noneLeft _))))) (by decide +kernel)
theorem n07144 : Solved ⟨6,0x420c0a611907,3,0x101100000000000000000⟩ :=
  smaller 0x543210 0x5643210 5 (by decide +kernel)
theorem n07145 : Solved ⟨6,0x440c0a611907,3,0x101000000000000000000⟩ :=
  smaller 0x543210 0x5643210 5 (by decide +kernel)
theorem n07146 : Solved ⟨6,0x480c0a611907,3,0x100000000000000000000⟩ :=
  smaller 0x543210 0x5643210 5 (by decide +kernel)
theorem n07147 : Solved ⟨6,0x500c0a611907,3,0x0⟩ :=
  smaller 0x543210 0x5643210 5 (by decide +kernel)
theorem n07018 : Solved ⟨5,0xc0a611907,4,0x101140001011400140000⟩ :=
  fork (s:=⟨5,0xc0a611907,4,0x101140001011400140000⟩) (includeChild 18 n07019 (includeChild 20 n07081 (includeChild 34 n07082 (includeChild 36 n07132 (includeChild 40 n07133 (includeChild 48 n07139 (includeChild 66 n07144 (includeChild 68 n07145 (includeChild 72 n07146 (includeChild 80 n07147 (noneLeft _))))))))))) (by decide +kernel)
theorem n07148 : Solved ⟨5,0x120a611907,4,0x101140001011400100000⟩ :=
  smaller 0x43201 0x6521430 4 (by decide +kernel)
theorem n07151 : Solved ⟨7,0x2422140a611907,2,0x101140001010000000000⟩ :=
  smaller 0x4365120 0x4365210 4 (by decide +kernel)
theorem n07153 : Solved ⟨8,0x302822140a611907,1,0x101140000000000000000⟩ :=
  smaller 0x57643201 0x6521430 6 (by decide +kernel)
theorem n07154 : Solved ⟨8,0x422822140a611907,1,0x101100000000000000000⟩ :=
  smaller 0x46375120 0x4365210 4 (by decide +kernel)
theorem n07156 : Solved ⟨9,0x48442822140a611907,0,0x100000000000000000000⟩ :=
  smaller 0x486375120 0x4365210 7 (by decide +kernel)
theorem n07157 : Solved ⟨9,0x50442822140a611907,0,0x0⟩ :=
  identify 615 0xbecdfa9476538021 0x2534610 (by decide +kernel)
theorem n07155 : Solved ⟨8,0x442822140a611907,1,0x101000000000000000000⟩ :=
  fork (s:=⟨8,0x442822140a611907,1,0x101000000000000000000⟩) (includeChild 72 n07156 (includeChild 80 n07157 (noneLeft _))) (by decide +kernel)
theorem n07158 : Solved ⟨8,0x482822140a611907,1,0x100000000000000000000⟩ :=
  smaller 0x75643201 0x6521430 7 (by decide +kernel)
theorem n07159 : Solved ⟨8,0x502822140a611907,1,0x0⟩ :=
  smaller 0x75643201 0x6521430 7 (by decide +kernel)
theorem n07152 : Solved ⟨7,0x2822140a611907,2,0x101140001000000000000⟩ :=
  fork (s:=⟨7,0x2822140a611907,2,0x101140001000000000000⟩) (includeChild 48 n07153 (includeChild 66 n07154 (includeChild 68 n07155 (includeChild 72 n07158 (includeChild 80 n07159 (noneLeft _)))))) (by decide +kernel)
theorem n07161 : Solved ⟨8,0x423022140a611907,1,0x101100000000000000000⟩ :=
  smaller 0x64375120 0x4365210 4 (by decide +kernel)
theorem n07163 : Solved ⟨9,0x48443022140a611907,0,0x100000000000000000000⟩ :=
  identify 613 0xbecdfa9476583021 0x2534610 (by decide +kernel)
theorem n07164 : Solved ⟨9,0x50443022140a611907,0,0x0⟩ :=
  smaller 0x658734210 0x5634120 6 (by decide +kernel)
theorem n07162 : Solved ⟨8,0x443022140a611907,1,0x101000000000000000000⟩ :=
  fork (s:=⟨8,0x443022140a611907,1,0x101000000000000000000⟩) (includeChild 72 n07163 (includeChild 80 n07164 (noneLeft _))) (by decide +kernel)
theorem n07165 : Solved ⟨8,0x483022140a611907,1,0x100000000000000000000⟩ :=
  smaller 0x75634201 0x6512340 7 (by decide +kernel)
theorem n07166 : Solved ⟨8,0x503022140a611907,1,0x0⟩ :=
  smaller 0x75634201 0x6512340 7 (by decide +kernel)
theorem n07160 : Solved ⟨7,0x3022140a611907,2,0x101140000000000000000⟩ :=
  fork (s:=⟨7,0x3022140a611907,2,0x101140000000000000000⟩) (includeChild 66 n07161 (includeChild 68 n07162 (includeChild 72 n07165 (includeChild 80 n07166 (noneLeft _))))) (by decide +kernel)
theorem n07167 : Solved ⟨7,0x4222140a611907,2,0x101100000000000000000⟩ :=
  smaller 0x4365120 0x4365210 4 (by decide +kernel)
theorem n07169 : Solved ⟨8,0x484422140a611907,1,0x100000000000000000000⟩ :=
  smaller 0x47365120 0x4365210 6 (by decide +kernel)
theorem n07170 : Solved ⟨8,0x504422140a611907,1,0x0⟩ :=
  smaller 0x57634210 0x5634120 6 (by decide +kernel)
theorem n07168 : Solved ⟨7,0x4422140a611907,2,0x101000000000000000000⟩ :=
  fork (s:=⟨7,0x4422140a611907,2,0x101000000000000000000⟩) (includeChild 72 n07169 (includeChild 80 n07170 (noneLeft _))) (by decide +kernel)
theorem n07172 : Solved ⟨8,0x504822140a611907,1,0x0⟩ :=
  smaller 0x57643201 0x5621430 6 (by decide +kernel)
theorem n07171 : Solved ⟨7,0x4822140a611907,2,0x100000000000000000000⟩ :=
  fork (s:=⟨7,0x4822140a611907,2,0x100000000000000000000⟩) (includeChild 80 n07172 (noneLeft _)) (by decide +kernel)
theorem n07173 : Solved ⟨7,0x5022140a611907,2,0x0⟩ :=
  fork (s:=⟨7,0x5022140a611907,2,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n07150 : Solved ⟨6,0x22140a611907,3,0x101140001011000000000⟩ :=
  fork (s:=⟨6,0x22140a611907,3,0x101140001011000000000⟩) (includeChild 36 n07151 (includeChild 40 n07152 (includeChild 48 n07160 (includeChild 66 n07167 (includeChild 68 n07168 (includeChild 72 n07171 (includeChild 80 n07173 (noneLeft _)))))))) (by decide +kernel)
theorem n07174 : Solved ⟨6,0x24140a611907,3,0x101140001010000000000⟩ :=
  smaller 0x534210 0x6534120 5 (by decide +kernel)
theorem n07175 : Solved ⟨6,0x28140a611907,3,0x101140001000000000000⟩ :=
  smaller 0x543201 0x6521430 5 (by decide +kernel)
theorem n07176 : Solved ⟨6,0x30140a611907,3,0x101140000000000000000⟩ :=
  smaller 0x534210 0x6534120 5 (by decide +kernel)
theorem n07177 : Solved ⟨6,0x42140a611907,3,0x101100000000000000000⟩ :=
  smaller 0x543210 0x5643210 5 (by decide +kernel)
theorem n07178 : Solved ⟨6,0x44140a611907,3,0x101000000000000000000⟩ :=
  smaller 0x543210 0x5643210 5 (by decide +kernel)
theorem n07179 : Solved ⟨6,0x48140a611907,3,0x100000000000000000000⟩ :=
  smaller 0x543210 0x5643210 5 (by decide +kernel)
theorem n07180 : Solved ⟨6,0x50140a611907,3,0x0⟩ :=
  smaller 0x543210 0x5643210 5 (by decide +kernel)
theorem n07149 : Solved ⟨5,0x140a611907,4,0x101140001011400000000⟩ :=
  fork (s:=⟨5,0x140a611907,4,0x101140001011400000000⟩) (includeChild 34 n07150 (includeChild 36 n07174 (includeChild 40 n07175 (includeChild 48 n07176 (includeChild 66 n07177 (includeChild 68 n07178 (includeChild 72 n07179 (includeChild 80 n07180 (noneLeft _))))))))) (by decide +kernel)
theorem n07182 : Solved ⟨6,0x24220a611907,3,0x101140001010000000000⟩ :=
  smaller 0x354120 0x4365210 4 (by decide +kernel)
theorem n07184 : Solved ⟨7,0x3028220a611907,2,0x101140000000000000000⟩ :=
  smaller 0x4653201 0x6521430 5 (by decide +kernel)
theorem n07185 : Solved ⟨7,0x4228220a611907,2,0x101100000000000000000⟩ :=
  smaller 0x5364120 0x4365210 4 (by decide +kernel)
theorem n07186 : Solved ⟨7,0x4428220a611907,2,0x101000000000000000000⟩ :=
  smaller 0x5364120 0x4365210 4 (by decide +kernel)
theorem n07187 : Solved ⟨7,0x4828220a611907,2,0x100000000000000000000⟩ :=
  smaller 0x6534120 0x4365210 6 (by decide +kernel)
theorem n07188 : Solved ⟨7,0x5028220a611907,2,0x0⟩ :=
  smaller 0x6453201 0x6521430 6 (by decide +kernel)
theorem n07183 : Solved ⟨6,0x28220a611907,3,0x101140001000000000000⟩ :=
  fork (s:=⟨6,0x28220a611907,3,0x101140001000000000000⟩) (includeChild 48 n07184 (includeChild 66 n07185 (includeChild 68 n07186 (includeChild 72 n07187 (includeChild 80 n07188 (noneLeft _)))))) (by decide +kernel)
theorem n07190 : Solved ⟨7,0x4230220a611907,2,0x101100000000000000000⟩ :=
  smaller 0x5364120 0x4365210 4 (by decide +kernel)
theorem n07191 : Solved ⟨7,0x4430220a611907,2,0x101000000000000000000⟩ :=
  smaller 0x5364120 0x4365210 4 (by decide +kernel)
theorem n07192 : Solved ⟨7,0x4830220a611907,2,0x100000000000000000000⟩ :=
  smaller 0x3456012 0x2143560 4 (by decide +kernel)
theorem n07193 : Solved ⟨7,0x5030220a611907,2,0x0⟩ :=
  smaller 0x3654102 0x3421650 5 (by decide +kernel)
theorem n07189 : Solved ⟨6,0x30220a611907,3,0x101140000000000000000⟩ :=
  fork (s:=⟨6,0x30220a611907,3,0x101140000000000000000⟩) (includeChild 66 n07190 (includeChild 68 n07191 (includeChild 72 n07192 (includeChild 80 n07193 (noneLeft _))))) (by decide +kernel)
theorem n07194 : Solved ⟨6,0x42220a611907,3,0x101100000000000000000⟩ :=
  smaller 0x354120 0x4365210 4 (by decide +kernel)
theorem n07195 : Solved ⟨6,0x44220a611907,3,0x101000000000000000000⟩ :=
  smaller 0x354120 0x4365210 4 (by decide +kernel)
theorem n07196 : Solved ⟨6,0x48220a611907,3,0x100000000000000000000⟩ :=
  smaller 0x534120 0x4365210 5 (by decide +kernel)
theorem n07197 : Solved ⟨6,0x50220a611907,3,0x0⟩ :=
  fork (s:=⟨6,0x50220a611907,3,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n07181 : Solved ⟨5,0x220a611907,4,0x101140001011000000000⟩ :=
  fork (s:=⟨5,0x220a611907,4,0x101140001011000000000⟩) (includeChild 36 n07182 (includeChild 40 n07183 (includeChild 48 n07189 (includeChild 66 n07194 (includeChild 68 n07195 (includeChild 72 n07196 (includeChild 80 n07197 (noneLeft _)))))))) (by decide +kernel)
theorem n07199 : Solved ⟨6,0x28240a611907,3,0x101140001000000000000⟩ :=
  smaller 0x453201 0x6521430 4 (by decide +kernel)
theorem n07200 : Solved ⟨6,0x30240a611907,3,0x101140000000000000000⟩ :=
  smaller 0x354102 0x3412650 4 (by decide +kernel)
theorem n07201 : Solved ⟨6,0x42240a611907,3,0x101100000000000000000⟩ :=
  smaller 0x453210 0x5643210 4 (by decide +kernel)
theorem n07202 : Solved ⟨6,0x44240a611907,3,0x101000000000000000000⟩ :=
  smaller 0x354120 0x4365120 4 (by decide +kernel)
theorem n07203 : Solved ⟨6,0x48240a611907,3,0x100000000000000000000⟩ :=
  smaller 0x534120 0x4365120 5 (by decide +kernel)
theorem n07204 : Solved ⟨6,0x50240a611907,3,0x0⟩ :=
  fork (s:=⟨6,0x50240a611907,3,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n07198 : Solved ⟨5,0x240a611907,4,0x101140001010000000000⟩ :=
  fork (s:=⟨5,0x240a611907,4,0x101140001010000000000⟩) (includeChild 40 n07199 (includeChild 48 n07200 (includeChild 66 n07201 (includeChild 68 n07202 (includeChild 72 n07203 (includeChild 80 n07204 (noneLeft _))))))) (by decide +kernel)
theorem n07205 : Solved ⟨5,0x280a611907,4,0x101140001000000000000⟩ :=
  smaller 0x43201 0x6521430 4 (by decide +kernel)
theorem n07206 : Solved ⟨5,0x300a611907,4,0x101140000000000000000⟩ :=
  smaller 0x43201 0x6521430 4 (by decide +kernel)
theorem n07207 : Solved ⟨5,0x420a611907,4,0x101100000000000000000⟩ :=
  smaller 0x43210 0x5643210 4 (by decide +kernel)
theorem n07208 : Solved ⟨5,0x440a611907,4,0x101000000000000000000⟩ :=
  smaller 0x43210 0x5643210 4 (by decide +kernel)
theorem n07209 : Solved ⟨5,0x480a611907,4,0x100000000000000000000⟩ :=
  smaller 0x43210 0x5643210 4 (by decide +kernel)
theorem n07210 : Solved ⟨5,0x500a611907,4,0x0⟩ :=
  smaller 0x43210 0x5643210 4 (by decide +kernel)
theorem n07017 : Solved ⟨4,0xa611907,5,0x101140001011400141000⟩ :=
  fork (s:=⟨4,0xa611907,5,0x101140001011400141000⟩) (includeChild 12 n07018 (includeChild 18 n07148 (includeChild 20 n07149 (includeChild 34 n07181 (includeChild 36 n07198 (includeChild 40 n07205 (includeChild 48 n07206 (includeChild 66 n07207 (includeChild 68 n07208 (includeChild 72 n07209 (includeChild 80 n07210 (noneLeft _)))))))))))) (by decide +kernel)
theorem n07211 : Solved ⟨4,0xc611907,5,0x101140001011400140000⟩ :=
  smaller 0x3210 0x6543120 3 (by decide +kernel)
theorem n07212 : Solved ⟨4,0x12611907,5,0x101140001011400100000⟩ :=
  smaller 0x3210 0x6534210 3 (by decide +kernel)
theorem n07213 : Solved ⟨4,0x14611907,5,0x101140001011400000000⟩ :=
  smaller 0x3210 0x6534210 3 (by decide +kernel)
theorem n07214 : Solved ⟨4,0x22611907,5,0x101140001011000000000⟩ :=
  smaller 0x3120 0x4365210 3 (by decide +kernel)
theorem n07215 : Solved ⟨4,0x24611907,5,0x101140001010000000000⟩ :=
  smaller 0x3120 0x4365210 3 (by decide +kernel)
theorem n07216 : Solved ⟨4,0x28611907,5,0x101140001000000000000⟩ :=
  smaller 0x3201 0x6521430 3 (by decide +kernel)
theorem n07217 : Solved ⟨4,0x30611907,5,0x101140000000000000000⟩ :=
  smaller 0x3210 0x6534210 3 (by decide +kernel)
theorem n07218 : Solved ⟨4,0x42611907,5,0x101100000000000000000⟩ :=
  smaller 0x3210 0x5643210 3 (by decide +kernel)
theorem n07219 : Solved ⟨4,0x44611907,5,0x101000000000000000000⟩ :=
  smaller 0x3210 0x5643210 3 (by decide +kernel)
theorem n07220 : Solved ⟨4,0x48611907,5,0x100000000000000000000⟩ :=
  smaller 0x3210 0x5643210 3 (by decide +kernel)
theorem n07221 : Solved ⟨4,0x50611907,5,0x0⟩ :=
  smaller 0x3210 0x5643210 3 (by decide +kernel)
theorem n07016 : Solved ⟨3,0x611907,6,0x101140001011400141400⟩ :=
  fork (s:=⟨3,0x611907,6,0x101140001011400141400⟩) (includeChild 10 n07017 (includeChild 12 n07211 (includeChild 18 n07212 (includeChild 20 n07213 (includeChild 34 n07214 (includeChild 36 n07215 (includeChild 40 n07216 (includeChild 48 n07217 (includeChild 66 n07218 (includeChild 68 n07219 (includeChild 72 n07220 (includeChild 80 n07221 (noneLeft _))))))))))))) (by decide +kernel)
end Prism.Frontier
end

section
set_option genInjectivity false
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 16384
namespace Prism.Frontier
theorem n07228 : Solved ⟨9,0x242114120c0a621907,0,0x101120001010000000000⟩ :=
  identify 424 0xfedba9c654378210 0x6430521 (by decide +kernel)
theorem n07229 : Solved ⟨9,0x282114120c0a621907,0,0x101120001000000000000⟩ :=
  identify 420 0xfedab9c645783201 0x6240531 (by decide +kernel)
theorem n07230 : Solved ⟨9,0x302114120c0a621907,0,0x101120000000000000000⟩ :=
  smaller 0x874365210 0x6534210 8 (by decide +kernel)
theorem n07231 : Solved ⟨9,0x412114120c0a621907,0,0x101100000000000000000⟩ :=
  identify 980 0xfedc9ab874635201 0x6523401 (by decide +kernel)
theorem n07232 : Solved ⟨9,0x442114120c0a621907,0,0x101000000000000000000⟩ :=
  identify 990 0xfedcba9876543210 0x6543021 (by decide +kernel)
theorem n07233 : Solved ⟨9,0x482114120c0a621907,0,0x100000000000000000000⟩ :=
  identify 987 0xfedcab9876453201 0x6524031 (by decide +kernel)
theorem n07234 : Solved ⟨9,0x502114120c0a621907,0,0x0⟩ :=
  smaller 0x874365210 0x6534210 8 (by decide +kernel)
theorem n07227 : Solved ⟨8,0x2114120c0a621907,1,0x101120001011000000000⟩ :=
  fork (s:=⟨8,0x2114120c0a621907,1,0x101120001011000000000⟩) (includeChild 36 n07228 (includeChild 40 n07229 (includeChild 48 n07230 (includeChild 65 n07231 (includeChild 68 n07232 (includeChild 72 n07233 (includeChild 80 n07234 (noneLeft _)))))))) (by decide +kernel)
theorem n07236 : Solved ⟨9,0x282414120c0a621907,0,0x101120001000000000000⟩ :=
  identify 707 0xfeda9bc657843210 0x6045231 (by decide +kernel)
theorem n07237 : Solved ⟨9,0x302414120c0a621907,0,0x101120000000000000000⟩ :=
  smaller 0x874365210 0x6534210 8 (by decide +kernel)
theorem n07238 : Solved ⟨9,0x412414120c0a621907,0,0x101100000000000000000⟩ :=
  smaller 0x786543210 0x5643210 7 (by decide +kernel)
theorem n07239 : Solved ⟨9,0x442414120c0a621907,0,0x101000000000000000000⟩ :=
  overfull 2 (by decide +kernel)
theorem n07240 : Solved ⟨9,0x482414120c0a621907,0,0x100000000000000000000⟩ :=
  identify 789 0xa9fedcb876543102 0x654213 (by decide +kernel)
theorem n07241 : Solved ⟨9,0x502414120c0a621907,0,0x0⟩ :=
  smaller 0x874365210 0x6534210 8 (by decide +kernel)
theorem n07235 : Solved ⟨8,0x2414120c0a621907,1,0x101120001010000000000⟩ :=
  fork (s:=⟨8,0x2414120c0a621907,1,0x101120001010000000000⟩) (includeChild 40 n07236 (includeChild 48 n07237 (includeChild 65 n07238 (includeChild 68 n07239 (includeChild 72 n07240 (includeChild 80 n07241 (noneLeft _))))))) (by decide +kernel)
theorem n07243 : Solved ⟨9,0x302814120c0a621907,0,0x101120000000000000000⟩ :=
  identify 702 0xfeda9bc467835201 0x6025341 (by decide +kernel)
theorem n07244 : Solved ⟨9,0x412814120c0a621907,0,0x101100000000000000000⟩ :=
  smaller 0x786543210 0x5643210 7 (by decide +kernel)
theorem n07245 : Solved ⟨9,0x442814120c0a621907,0,0x101000000000000000000⟩ :=
  smaller 0x786543210 0x5643210 7 (by decide +kernel)
theorem n07246 : Solved ⟨9,0x482814120c0a621907,0,0x100000000000000000000⟩ :=
  overfull 3 (by decide +kernel)
theorem n07247 : Solved ⟨9,0x502814120c0a621907,0,0x0⟩ :=
  identify 780 0xa9fedcb874635012 0x652341 (by decide +kernel)
theorem n07242 : Solved ⟨8,0x2814120c0a621907,1,0x101120001000000000000⟩ :=
  fork (s:=⟨8,0x2814120c0a621907,1,0x101120001000000000000⟩) (includeChild 48 n07243 (includeChild 65 n07244 (includeChild 68 n07245 (includeChild 72 n07246 (includeChild 80 n07247 (noneLeft _)))))) (by decide +kernel)
theorem n07248 : Solved ⟨8,0x3014120c0a621907,1,0x101120000000000000000⟩ :=
  smaller 0x74365210 0x6534210 7 (by decide +kernel)
theorem n07249 : Solved ⟨8,0x4114120c0a621907,1,0x101100000000000000000⟩ :=
  smaller 0x76543210 0x5643210 7 (by decide +kernel)
theorem n07250 : Solved ⟨8,0x4414120c0a621907,1,0x101000000000000000000⟩ :=
  smaller 0x76543210 0x5643210 7 (by decide +kernel)
theorem n07251 : Solved ⟨8,0x4814120c0a621907,1,0x100000000000000000000⟩ :=
  smaller 0x76543210 0x5643210 7 (by decide +kernel)
theorem n07252 : Solved ⟨8,0x5014120c0a621907,1,0x0⟩ :=
  smaller 0x76543210 0x5643210 7 (by decide +kernel)
theorem n07226 : Solved ⟨7,0x14120c0a621907,2,0x101120001011200000000⟩ :=
  fork (s:=⟨7,0x14120c0a621907,2,0x101120001011200000000⟩) (includeChild 33 n07227 (includeChild 36 n07235 (includeChild 40 n07242 (includeChild 48 n07248 (includeChild 65 n07249 (includeChild 68 n07250 (includeChild 72 n07251 (includeChild 80 n07252 (noneLeft _))))))))) (by decide +kernel)
theorem n07255 : Solved ⟨9,0x282421120c0a621907,0,0x101120001000000000000⟩ :=
  identify 214 0xfedcba9547683210 0x6420351 (by decide +kernel)
theorem n07256 : Solved ⟨9,0x302421120c0a621907,0,0x101120000000000000000⟩ :=
  identify 206 0xfedacb9478536201 0x6243051 (by decide +kernel)
theorem n07257 : Solved ⟨9,0x412421120c0a621907,0,0x101100000000000000000⟩ :=
  identify 459 0xcbfe9da587463120 0x4625310 (by decide +kernel)
theorem n07258 : Solved ⟨9,0x442421120c0a621907,0,0x101000000000000000000⟩ :=
  identify 495 0xfecba9d854367210 0x6430521 (by decide +kernel)
theorem n07259 : Solved ⟨9,0x482421120c0a621907,0,0x100000000000000000000⟩ :=
  identify 460 0xcbfead9587463120 0x4625013 (by decide +kernel)
theorem n07260 : Solved ⟨9,0x502421120c0a621907,0,0x0⟩ :=
  identify 387 0xfeab9cd847365201 0x6230451 (by decide +kernel)
theorem n07254 : Solved ⟨8,0x2421120c0a621907,1,0x101120001010000000000⟩ :=
  fork (s:=⟨8,0x2421120c0a621907,1,0x101120001010000000000⟩) (includeChild 40 n07255 (includeChild 48 n07256 (includeChild 65 n07257 (includeChild 68 n07258 (includeChild 72 n07259 (includeChild 80 n07260 (noneLeft _))))))) (by decide +kernel)
theorem n07262 : Solved ⟨9,0x302821120c0a621907,0,0x101120000000000000000⟩ :=
  identify 209 0xfedbac9485673201 0x6240351 (by decide +kernel)
theorem n07263 : Solved ⟨9,0x412821120c0a621907,0,0x101100000000000000000⟩ :=
  identify 339 0xa9cbfed458763012 0x2465310 (by decide +kernel)
theorem n07264 : Solved ⟨9,0x442821120c0a621907,0,0x101000000000000000000⟩ :=
  identify 481 0xcbfead9584673120 0x4625013 (by decide +kernel)
theorem n07265 : Solved ⟨9,0x482821120c0a621907,0,0x100000000000000000000⟩ :=
  overfull 3 (by decide +kernel)
theorem n07266 : Solved ⟨9,0x502821120c0a621907,0,0x0⟩ :=
  identify 478 0xbafecd9485673021 0x2645031 (by decide +kernel)
theorem n07261 : Solved ⟨8,0x2821120c0a621907,1,0x101120001000000000000⟩ :=
  fork (s:=⟨8,0x2821120c0a621907,1,0x101120001000000000000⟩) (includeChild 48 n07262 (includeChild 65 n07263 (includeChild 68 n07264 (includeChild 72 n07265 (includeChild 80 n07266 (noneLeft _)))))) (by decide +kernel)
theorem n07268 : Solved ⟨9,0x413021120c0a621907,0,0x101100000000000000000⟩ :=
  identify 362 0xa9fecdb487563021 0x2645301 (by decide +kernel)
theorem n07269 : Solved ⟨9,0x443021120c0a621907,0,0x101000000000000000000⟩ :=
  identify 407 0xfecb9ad875436210 0x6430251 (by decide +kernel)
theorem n07270 : Solved ⟨9,0x483021120c0a621907,0,0x100000000000000000000⟩ :=
  identify 451 0xbafecd9487563021 0x2645031 (by decide +kernel)
theorem n07271 : Solved ⟨9,0x503021120c0a621907,0,0x0⟩ :=
  identify 479 0xfebac9d843675201 0x6230541 (by decide +kernel)
theorem n07267 : Solved ⟨8,0x3021120c0a621907,1,0x101120000000000000000⟩ :=
  fork (s:=⟨8,0x3021120c0a621907,1,0x101120000000000000000⟩) (includeChild 65 n07268 (includeChild 68 n07269 (includeChild 72 n07270 (includeChild 80 n07271 (noneLeft _))))) (by decide +kernel)
theorem n07273 : Solved ⟨9,0x444121120c0a621907,0,0x101000000000000000000⟩ :=
  smaller 0x687543210 0x5643210 7 (by decide +kernel)
theorem n07274 : Solved ⟨9,0x484121120c0a621907,0,0x100000000000000000000⟩ :=
  smaller 0x687543210 0x5643210 7 (by decide +kernel)
theorem n07275 : Solved ⟨9,0x504121120c0a621907,0,0x0⟩ :=
  smaller 0x687543210 0x5643210 7 (by decide +kernel)
theorem n07272 : Solved ⟨8,0x4121120c0a621907,1,0x101100000000000000000⟩ :=
  fork (s:=⟨8,0x4121120c0a621907,1,0x101100000000000000000⟩) (includeChild 68 n07273 (includeChild 72 n07274 (includeChild 80 n07275 (noneLeft _)))) (by decide +kernel)
theorem n07277 : Solved ⟨9,0x484421120c0a621907,0,0x100000000000000000000⟩ :=
  identify 463 0xcbedaf9567483120 0x4526013 (by decide +kernel)
theorem n07278 : Solved ⟨9,0x504421120c0a621907,0,0x0⟩ :=
  identify 355 0xedacb9f647853201 0x5243061 (by decide +kernel)
theorem n07276 : Solved ⟨8,0x4421120c0a621907,1,0x101000000000000000000⟩ :=
  fork (s:=⟨8,0x4421120c0a621907,1,0x101000000000000000000⟩) (includeChild 72 n07277 (includeChild 80 n07278 (noneLeft _))) (by decide +kernel)
theorem n07280 : Solved ⟨9,0x504821120c0a621907,0,0x0⟩ :=
  identify 453 0xbaedcf9468573021 0x2546031 (by decide +kernel)
theorem n07279 : Solved ⟨8,0x4821120c0a621907,1,0x100000000000000000000⟩ :=
  fork (s:=⟨8,0x4821120c0a621907,1,0x100000000000000000000⟩) (includeChild 80 n07280 (noneLeft _)) (by decide +kernel)
theorem n07281 : Solved ⟨8,0x5021120c0a621907,1,0x0⟩ :=
  fork (s:=⟨8,0x5021120c0a621907,1,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n07253 : Solved ⟨7,0x21120c0a621907,2,0x101120001011000000000⟩ :=
  fork (s:=⟨7,0x21120c0a621907,2,0x101120001011000000000⟩) (includeChild 36 n07254 (includeChild 40 n07261 (includeChild 48 n07267 (includeChild 65 n07272 (includeChild 68 n07276 (includeChild 72 n07279 (includeChild 80 n07281 (noneLeft _)))))))) (by decide +kernel)
theorem n07284 : Solved ⟨9,0x302824120c0a621907,0,0x101120000000000000000⟩ :=
  identify 222 0xfeda9bc468573201 0x6024351 (by decide +kernel)
theorem n07285 : Solved ⟨9,0x412824120c0a621907,0,0x101100000000000000000⟩ :=
  smaller 0x768543210 0x5643210 6 (by decide +kernel)
theorem n07286 : Solved ⟨9,0x442824120c0a621907,0,0x101000000000000000000⟩ :=
  identify 743 0xfecba9d857643210 0x6405321 (by decide +kernel)
theorem n07287 : Solved ⟨9,0x482824120c0a621907,0,0x100000000000000000000⟩ :=
  overfull 3 (by decide +kernel)
theorem n07288 : Solved ⟨9,0x502824120c0a621907,0,0x0⟩ :=
  identify 644 0xfea9bcd864573201 0x6024531 (by decide +kernel)
theorem n07283 : Solved ⟨8,0x2824120c0a621907,1,0x101120001000000000000⟩ :=
  fork (s:=⟨8,0x2824120c0a621907,1,0x101120001000000000000⟩) (includeChild 48 n07284 (includeChild 65 n07285 (includeChild 68 n07286 (includeChild 72 n07287 (includeChild 80 n07288 (noneLeft _)))))) (by decide +kernel)
theorem n07290 : Solved ⟨9,0x413024120c0a621907,0,0x101100000000000000000⟩ :=
  smaller 0x768543210 0x5643210 6 (by decide +kernel)
theorem n07291 : Solved ⟨9,0x443024120c0a621907,0,0x101000000000000000000⟩ :=
  identify 500 0xfea9bcd843756210 0x6034521 (by decide +kernel)
theorem n07292 : Solved ⟨9,0x483024120c0a621907,0,0x100000000000000000000⟩ :=
  identify 487 0xfea9bcd864753201 0x6024531 (by decide +kernel)
theorem n07293 : Solved ⟨9,0x503024120c0a621907,0,0x0⟩ :=
  identify 488 0xfea9bcd846375201 0x6023541 (by decide +kernel)
theorem n07289 : Solved ⟨8,0x3024120c0a621907,1,0x101120000000000000000⟩ :=
  fork (s:=⟨8,0x3024120c0a621907,1,0x101120000000000000000⟩) (includeChild 65 n07290 (includeChild 68 n07291 (includeChild 72 n07292 (includeChild 80 n07293 (noneLeft _))))) (by decide +kernel)
theorem n07294 : Solved ⟨8,0x4124120c0a621907,1,0x101100000000000000000⟩ :=
  smaller 0x67543210 0x5643210 6 (by decide +kernel)
theorem n07296 : Solved ⟨9,0x484424120c0a621907,0,0x100000000000000000000⟩ :=
  smaller 0x687543210 0x5643210 7 (by decide +kernel)
theorem n07297 : Solved ⟨9,0x504424120c0a621907,0,0x0⟩ :=
  smaller 0x687543210 0x5643210 7 (by decide +kernel)
theorem n07295 : Solved ⟨8,0x4424120c0a621907,1,0x101000000000000000000⟩ :=
  fork (s:=⟨8,0x4424120c0a621907,1,0x101000000000000000000⟩) (includeChild 72 n07296 (includeChild 80 n07297 (noneLeft _))) (by decide +kernel)
theorem n07299 : Solved ⟨9,0x504824120c0a621907,0,0x0⟩ :=
  identify 646 0xeda9cbf685473210 0x5042631 (by decide +kernel)
theorem n07298 : Solved ⟨8,0x4824120c0a621907,1,0x100000000000000000000⟩ :=
  fork (s:=⟨8,0x4824120c0a621907,1,0x100000000000000000000⟩) (includeChild 80 n07299 (noneLeft _)) (by decide +kernel)
theorem n07300 : Solved ⟨8,0x5024120c0a621907,1,0x0⟩ :=
  fork (s:=⟨8,0x5024120c0a621907,1,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n07282 : Solved ⟨7,0x24120c0a621907,2,0x101120001010000000000⟩ :=
  fork (s:=⟨7,0x24120c0a621907,2,0x101120001010000000000⟩) (includeChild 40 n07283 (includeChild 48 n07289 (includeChild 65 n07294 (includeChild 68 n07295 (includeChild 72 n07298 (includeChild 80 n07300 (noneLeft _))))))) (by decide +kernel)
theorem n07303 : Solved ⟨9,0x413028120c0a621907,0,0x101100000000000000000⟩ :=
  smaller 0x768543210 0x5643210 6 (by decide +kernel)
theorem n07304 : Solved ⟨9,0x443028120c0a621907,0,0x101000000000000000000⟩ :=
  smaller 0x768543210 0x5643210 6 (by decide +kernel)
theorem n07305 : Solved ⟨9,0x483028120c0a621907,0,0x100000000000000000000⟩ :=
  overfull 3 (by decide +kernel)
theorem n07306 : Solved ⟨9,0x503028120c0a621907,0,0x0⟩ :=
  identify 732 0xfecba9d846735201 0x6205341 (by decide +kernel)
theorem n07302 : Solved ⟨8,0x3028120c0a621907,1,0x101120000000000000000⟩ :=
  fork (s:=⟨8,0x3028120c0a621907,1,0x101120000000000000000⟩) (includeChild 65 n07303 (includeChild 68 n07304 (includeChild 72 n07305 (includeChild 80 n07306 (noneLeft _))))) (by decide +kernel)
theorem n07307 : Solved ⟨8,0x4128120c0a621907,1,0x101100000000000000000⟩ :=
  smaller 0x67543210 0x5643210 6 (by decide +kernel)
theorem n07308 : Solved ⟨8,0x4428120c0a621907,1,0x101000000000000000000⟩ :=
  smaller 0x67543210 0x5643210 6 (by decide +kernel)
theorem n07309 : Solved ⟨8,0x4828120c0a621907,1,0x100000000000000000000⟩ :=
  overfull 3 (by decide +kernel)
theorem n07310 : Solved ⟨8,0x5028120c0a621907,1,0x0⟩ :=
  fork (s:=⟨8,0x5028120c0a621907,1,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n07301 : Solved ⟨7,0x28120c0a621907,2,0x101120001000000000000⟩ :=
  fork (s:=⟨7,0x28120c0a621907,2,0x101120001000000000000⟩) (includeChild 48 n07302 (includeChild 65 n07307 (includeChild 68 n07308 (includeChild 72 n07309 (includeChild 80 n07310 (noneLeft _)))))) (by decide +kernel)
theorem n07312 : Solved ⟨8,0x4130120c0a621907,1,0x101100000000000000000⟩ :=
  smaller 0x67543210 0x5643210 6 (by decide +kernel)
theorem n07313 : Solved ⟨8,0x4430120c0a621907,1,0x101000000000000000000⟩ :=
  smaller 0x67543210 0x5643210 6 (by decide +kernel)
theorem n07314 : Solved ⟨8,0x4830120c0a621907,1,0x100000000000000000000⟩ :=
  smaller 0x67543210 0x5643210 6 (by decide +kernel)
theorem n07315 : Solved ⟨8,0x5030120c0a621907,1,0x0⟩ :=
  fork (s:=⟨8,0x5030120c0a621907,1,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n07311 : Solved ⟨7,0x30120c0a621907,2,0x101120000000000000000⟩ :=
  fork (s:=⟨7,0x30120c0a621907,2,0x101120000000000000000⟩) (includeChild 65 n07312 (includeChild 68 n07313 (includeChild 72 n07314 (includeChild 80 n07315 (noneLeft _))))) (by decide +kernel)
theorem n07316 : Solved ⟨7,0x41120c0a621907,2,0x101100000000000000000⟩ :=
  smaller 0x6543210 0x5643210 6 (by decide +kernel)
theorem n07317 : Solved ⟨7,0x44120c0a621907,2,0x101000000000000000000⟩ :=
  smaller 0x6543210 0x5643210 6 (by decide +kernel)
theorem n07318 : Solved ⟨7,0x48120c0a621907,2,0x100000000000000000000⟩ :=
  smaller 0x6543210 0x5643210 6 (by decide +kernel)
theorem n07319 : Solved ⟨7,0x50120c0a621907,2,0x0⟩ :=
  smaller 0x6543210 0x5643210 6 (by decide +kernel)
theorem n07225 : Solved ⟨6,0x120c0a621907,3,0x101120001011200100000⟩ :=
  fork (s:=⟨6,0x120c0a621907,3,0x101120001011200100000⟩) (includeChild 20 n07226 (includeChild 33 n07253 (includeChild 36 n07282 (includeChild 40 n07301 (includeChild 48 n07311 (includeChild 65 n07316 (includeChild 68 n07317 (includeChild 72 n07318 (includeChild 80 n07319 (noneLeft _)))))))))) (by decide +kernel)
theorem n07323 : Solved ⟨9,0x282421140c0a621907,0,0x101120001000000000000⟩ :=
  identify 704 0xfedcb9a563478210 0x6401235 (by decide +kernel)
theorem n07324 : Solved ⟨9,0x302421140c0a621907,0,0x101120000000000000000⟩ :=
  identify 425 0xfedcb9a583467210 0x6430125 (by decide +kernel)
theorem n07325 : Solved ⟨9,0x412421140c0a621907,0,0x101100000000000000000⟩ :=
  smaller 0x543876120 0x4365201 5 (by decide +kernel)
theorem n07326 : Solved ⟨9,0x442421140c0a621907,0,0x101000000000000000000⟩ :=
  overfull 2 (by decide +kernel)
theorem n07327 : Solved ⟨9,0x482421140c0a621907,0,0x100000000000000000000⟩ :=
  identify 496 0xcbfeda9586734120 0x4651023 (by decide +kernel)
theorem n07328 : Solved ⟨9,0x502421140c0a621907,0,0x0⟩ :=
  identify 676 0xfeb9cda834657210 0x6304512 (by decide +kernel)
theorem n07322 : Solved ⟨8,0x2421140c0a621907,1,0x101120001010000000000⟩ :=
  fork (s:=⟨8,0x2421140c0a621907,1,0x101120001010000000000⟩) (includeChild 40 n07323 (includeChild 48 n07324 (includeChild 65 n07325 (includeChild 68 n07326 (includeChild 72 n07327 (includeChild 80 n07328 (noneLeft _))))))) (by decide +kernel)
theorem n07330 : Solved ⟨9,0x302821140c0a621907,0,0x101120000000000000000⟩ :=
  identify 422 0xfedcb9a584637210 0x6420135 (by decide +kernel)
theorem n07331 : Solved ⟨9,0x412821140c0a621907,0,0x101100000000000000000⟩ :=
  identify 404 0xcbfed9a587634120 0x4651230 (by decide +kernel)
theorem n07332 : Solved ⟨9,0x442821140c0a621907,0,0x101000000000000000000⟩ :=
  identify 497 0xcbfeda9586734120 0x4651023 (by decide +kernel)
theorem n07333 : Solved ⟨9,0x482821140c0a621907,0,0x100000000000000000000⟩ :=
  overfull 3 (by decide +kernel)
theorem n07334 : Solved ⟨9,0x502821140c0a621907,0,0x0⟩ :=
  identify 672 0xfeb9cda854673201 0x6204513 (by decide +kernel)
theorem n07329 : Solved ⟨8,0x2821140c0a621907,1,0x101120001000000000000⟩ :=
  fork (s:=⟨8,0x2821140c0a621907,1,0x101120001000000000000⟩) (includeChild 48 n07330 (includeChild 65 n07331 (includeChild 68 n07332 (includeChild 72 n07333 (includeChild 80 n07334 (noneLeft _)))))) (by decide +kernel)
theorem n07336 : Solved ⟨9,0x413021140c0a621907,0,0x101100000000000000000⟩ :=
  identify 518 0xfeabcd9845376201 0x6234510 (by decide +kernel)
theorem n07337 : Solved ⟨9,0x443021140c0a621907,0,0x101000000000000000000⟩ :=
  identify 529 0xfebc9da834756210 0x6340512 (by decide +kernel)
theorem n07338 : Solved ⟨9,0x483021140c0a621907,0,0x100000000000000000000⟩ :=
  identify 522 0xfecb9ad857463210 0x6420153 (by decide +kernel)
theorem n07339 : Solved ⟨9,0x503021140c0a621907,0,0x0⟩ :=
  identify 521 0xfecb9da843567210 0x6320514 (by decide +kernel)
theorem n07335 : Solved ⟨8,0x3021140c0a621907,1,0x101120000000000000000⟩ :=
  fork (s:=⟨8,0x3021140c0a621907,1,0x101120000000000000000⟩) (includeChild 65 n07336 (includeChild 68 n07337 (includeChild 72 n07338 (includeChild 80 n07339 (noneLeft _))))) (by decide +kernel)
theorem n07341 : Solved ⟨9,0x444121140c0a621907,0,0x101000000000000000000⟩ :=
  smaller 0x687543210 0x5643210 7 (by decide +kernel)
theorem n07342 : Solved ⟨9,0x484121140c0a621907,0,0x100000000000000000000⟩ :=
  smaller 0x687543210 0x5643210 7 (by decide +kernel)
theorem n07343 : Solved ⟨9,0x504121140c0a621907,0,0x0⟩ :=
  smaller 0x687543210 0x5643210 7 (by decide +kernel)
theorem n07340 : Solved ⟨8,0x4121140c0a621907,1,0x101100000000000000000⟩ :=
  fork (s:=⟨8,0x4121140c0a621907,1,0x101100000000000000000⟩) (includeChild 68 n07341 (includeChild 72 n07342 (includeChild 80 n07343 (noneLeft _)))) (by decide +kernel)
theorem n07345 : Solved ⟨9,0x484421140c0a621907,0,0x100000000000000000000⟩ :=
  identify 501 0xcbedfa9567834120 0x4561023 (by decide +kernel)
theorem n07346 : Solved ⟨9,0x504421140c0a621907,0,0x0⟩ :=
  identify 675 0xedbc9fa634857210 0x5340612 (by decide +kernel)
theorem n07344 : Solved ⟨8,0x4421140c0a621907,1,0x101000000000000000000⟩ :=
  fork (s:=⟨8,0x4421140c0a621907,1,0x101000000000000000000⟩) (includeChild 72 n07345 (includeChild 80 n07346 (noneLeft _))) (by decide +kernel)
theorem n07348 : Solved ⟨9,0x504821140c0a621907,0,0x0⟩ :=
  identify 665 0xedcb9af658437210 0x5420163 (by decide +kernel)
theorem n07347 : Solved ⟨8,0x4821140c0a621907,1,0x100000000000000000000⟩ :=
  fork (s:=⟨8,0x4821140c0a621907,1,0x100000000000000000000⟩) (includeChild 80 n07348 (noneLeft _)) (by decide +kernel)
theorem n07349 : Solved ⟨8,0x5021140c0a621907,1,0x0⟩ :=
  fork (s:=⟨8,0x5021140c0a621907,1,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n07321 : Solved ⟨7,0x21140c0a621907,2,0x101120001011000000000⟩ :=
  fork (s:=⟨7,0x21140c0a621907,2,0x101120001011000000000⟩) (includeChild 36 n07322 (includeChild 40 n07329 (includeChild 48 n07335 (includeChild 65 n07340 (includeChild 68 n07344 (includeChild 72 n07347 (includeChild 80 n07349 (noneLeft _)))))))) (by decide +kernel)
theorem n07352 : Solved ⟨9,0x302824140c0a621907,0,0x101120000000000000000⟩ :=
  identify 708 0xfeda9cb583467210 0x6041235 (by decide +kernel)
theorem n07353 : Solved ⟨9,0x412824140c0a621907,0,0x101100000000000000000⟩ :=
  smaller 0x768543210 0x5643210 6 (by decide +kernel)
theorem n07354 : Solved ⟨9,0x442824140c0a621907,0,0x101000000000000000000⟩ :=
  overfull 2 (by decide +kernel)
theorem n07355 : Solved ⟨9,0x482824140c0a621907,0,0x100000000000000000000⟩ :=
  overfull 3 (by decide +kernel)
theorem n07356 : Solved ⟨9,0x502824140c0a621907,0,0x0⟩ :=
  identify 797 0xa9fedcb867534102 0x654123 (by decide +kernel)
theorem n07351 : Solved ⟨8,0x2824140c0a621907,1,0x101120001000000000000⟩ :=
  fork (s:=⟨8,0x2824140c0a621907,1,0x101120001000000000000⟩) (includeChild 48 n07352 (includeChild 65 n07353 (includeChild 68 n07354 (includeChild 72 n07355 (includeChild 80 n07356 (noneLeft _)))))) (by decide +kernel)
theorem n07358 : Solved ⟨9,0x413024140c0a621907,0,0x101100000000000000000⟩ :=
  smaller 0x768543210 0x5643210 6 (by decide +kernel)
theorem n07359 : Solved ⟨9,0x443024140c0a621907,0,0x101000000000000000000⟩ :=
  overfull 2 (by decide +kernel)
theorem n07360 : Solved ⟨9,0x483024140c0a621907,0,0x100000000000000000000⟩ :=
  identify 795 0xa9fedcb876534102 0x654123 (by decide +kernel)
theorem n07361 : Solved ⟨9,0x503024140c0a621907,0,0x0⟩ :=
  identify 794 0xa9fedcb867345102 0x653124 (by decide +kernel)
theorem n07357 : Solved ⟨8,0x3024140c0a621907,1,0x101120000000000000000⟩ :=
  fork (s:=⟨8,0x3024140c0a621907,1,0x101120000000000000000⟩) (includeChild 65 n07358 (includeChild 68 n07359 (includeChild 72 n07360 (includeChild 80 n07361 (noneLeft _))))) (by decide +kernel)
theorem n07362 : Solved ⟨8,0x4124140c0a621907,1,0x101100000000000000000⟩ :=
  smaller 0x67543210 0x5643210 6 (by decide +kernel)
theorem n07363 : Solved ⟨8,0x4424140c0a621907,1,0x101000000000000000000⟩ :=
  overfull 2 (by decide +kernel)
theorem n07365 : Solved ⟨9,0x504824140c0a621907,0,0x0⟩ :=
  identify 796 0xa9edfcb687534102 0x564123 (by decide +kernel)
theorem n07364 : Solved ⟨8,0x4824140c0a621907,1,0x100000000000000000000⟩ :=
  fork (s:=⟨8,0x4824140c0a621907,1,0x100000000000000000000⟩) (includeChild 80 n07365 (noneLeft _)) (by decide +kernel)
theorem n07366 : Solved ⟨8,0x5024140c0a621907,1,0x0⟩ :=
  fork (s:=⟨8,0x5024140c0a621907,1,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n07350 : Solved ⟨7,0x24140c0a621907,2,0x101120001010000000000⟩ :=
  fork (s:=⟨7,0x24140c0a621907,2,0x101120001010000000000⟩) (includeChild 40 n07351 (includeChild 48 n07357 (includeChild 65 n07362 (includeChild 68 n07363 (includeChild 72 n07364 (includeChild 80 n07366 (noneLeft _))))))) (by decide +kernel)
theorem n07369 : Solved ⟨9,0x413028140c0a621907,0,0x101100000000000000000⟩ :=
  smaller 0x768543210 0x5643210 6 (by decide +kernel)
theorem n07370 : Solved ⟨9,0x443028140c0a621907,0,0x101000000000000000000⟩ :=
  smaller 0x768543210 0x5643210 6 (by decide +kernel)
theorem n07371 : Solved ⟨9,0x483028140c0a621907,0,0x100000000000000000000⟩ :=
  overfull 3 (by decide +kernel)
theorem n07372 : Solved ⟨9,0x503028140c0a621907,0,0x0⟩ :=
  identify 836 0xfea9cdb845673201 0x6025134 (by decide +kernel)
theorem n07368 : Solved ⟨8,0x3028140c0a621907,1,0x101120000000000000000⟩ :=
  fork (s:=⟨8,0x3028140c0a621907,1,0x101120000000000000000⟩) (includeChild 65 n07369 (includeChild 68 n07370 (includeChild 72 n07371 (includeChild 80 n07372 (noneLeft _))))) (by decide +kernel)
theorem n07373 : Solved ⟨8,0x4128140c0a621907,1,0x101100000000000000000⟩ :=
  smaller 0x67543210 0x5643210 6 (by decide +kernel)
theorem n07374 : Solved ⟨8,0x4428140c0a621907,1,0x101000000000000000000⟩ :=
  smaller 0x67543210 0x5643210 6 (by decide +kernel)
theorem n07375 : Solved ⟨8,0x4828140c0a621907,1,0x100000000000000000000⟩ :=
  overfull 3 (by decide +kernel)
theorem n07376 : Solved ⟨8,0x5028140c0a621907,1,0x0⟩ :=
  fork (s:=⟨8,0x5028140c0a621907,1,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n07367 : Solved ⟨7,0x28140c0a621907,2,0x101120001000000000000⟩ :=
  fork (s:=⟨7,0x28140c0a621907,2,0x101120001000000000000⟩) (includeChild 48 n07368 (includeChild 65 n07373 (includeChild 68 n07374 (includeChild 72 n07375 (includeChild 80 n07376 (noneLeft _)))))) (by decide +kernel)
theorem n07378 : Solved ⟨8,0x4130140c0a621907,1,0x101100000000000000000⟩ :=
  smaller 0x67543210 0x5643210 6 (by decide +kernel)
theorem n07379 : Solved ⟨8,0x4430140c0a621907,1,0x101000000000000000000⟩ :=
  smaller 0x67543210 0x5643210 6 (by decide +kernel)
theorem n07380 : Solved ⟨8,0x4830140c0a621907,1,0x100000000000000000000⟩ :=
  smaller 0x67543210 0x5643210 6 (by decide +kernel)
theorem n07381 : Solved ⟨8,0x5030140c0a621907,1,0x0⟩ :=
  fork (s:=⟨8,0x5030140c0a621907,1,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n07377 : Solved ⟨7,0x30140c0a621907,2,0x101120000000000000000⟩ :=
  fork (s:=⟨7,0x30140c0a621907,2,0x101120000000000000000⟩) (includeChild 65 n07378 (includeChild 68 n07379 (includeChild 72 n07380 (includeChild 80 n07381 (noneLeft _))))) (by decide +kernel)
theorem n07382 : Solved ⟨7,0x41140c0a621907,2,0x101100000000000000000⟩ :=
  smaller 0x6543210 0x5643210 6 (by decide +kernel)
theorem n07383 : Solved ⟨7,0x44140c0a621907,2,0x101000000000000000000⟩ :=
  smaller 0x6543210 0x5643210 6 (by decide +kernel)
theorem n07384 : Solved ⟨7,0x48140c0a621907,2,0x100000000000000000000⟩ :=
  smaller 0x6543210 0x5643210 6 (by decide +kernel)
theorem n07385 : Solved ⟨7,0x50140c0a621907,2,0x0⟩ :=
  smaller 0x6543210 0x5643210 6 (by decide +kernel)
theorem n07320 : Solved ⟨6,0x140c0a621907,3,0x101120001011200000000⟩ :=
  fork (s:=⟨6,0x140c0a621907,3,0x101120001011200000000⟩) (includeChild 33 n07321 (includeChild 36 n07350 (includeChild 40 n07367 (includeChild 48 n07377 (includeChild 65 n07382 (includeChild 68 n07383 (includeChild 72 n07384 (includeChild 80 n07385 (noneLeft _))))))))) (by decide +kernel)
theorem n07389 : Solved ⟨9,0x302824210c0a621907,0,0x101120000000000000000⟩ :=
  overfull 5 (by decide +kernel)
theorem n07390 : Solved ⟨9,0x412824210c0a621907,0,0x101100000000000000000⟩ :=
  smaller 0x743865120 0x4365201 5 (by decide +kernel)
theorem n07391 : Solved ⟨9,0x442824210c0a621907,0,0x101000000000000000000⟩ :=
  smaller 0x743865120 0x4365201 5 (by decide +kernel)
theorem n07392 : Solved ⟨9,0x482824210c0a621907,0,0x100000000000000000000⟩ :=
  overfull 3 (by decide +kernel)
theorem n07393 : Solved ⟨9,0x502824210c0a621907,0,0x0⟩ :=
  identify 963 0xdcfeba9864357120 0x4621053 (by decide +kernel)
theorem n07388 : Solved ⟨8,0x2824210c0a621907,1,0x101120001000000000000⟩ :=
  fork (s:=⟨8,0x2824210c0a621907,1,0x101120001000000000000⟩) (includeChild 48 n07389 (includeChild 65 n07390 (includeChild 68 n07391 (includeChild 72 n07392 (includeChild 80 n07393 (noneLeft _)))))) (by decide +kernel)
theorem n07395 : Solved ⟨9,0x413024210c0a621907,0,0x101100000000000000000⟩ :=
  smaller 0x743865120 0x4365201 5 (by decide +kernel)
theorem n07396 : Solved ⟨9,0x443024210c0a621907,0,0x101000000000000000000⟩ :=
  smaller 0x743865120 0x4365201 5 (by decide +kernel)
theorem n07397 : Solved ⟨9,0x483024210c0a621907,0,0x100000000000000000000⟩ :=
  identify 461 0xdcfeba9786435120 0x4621053 (by decide +kernel)
theorem n07398 : Solved ⟨9,0x503024210c0a621907,0,0x0⟩ :=
  identify 390 0xfebc9da846357201 0x6230415 (by decide +kernel)
theorem n07394 : Solved ⟨8,0x3024210c0a621907,1,0x101120000000000000000⟩ :=
  fork (s:=⟨8,0x3024210c0a621907,1,0x101120000000000000000⟩) (includeChild 65 n07395 (includeChild 68 n07396 (includeChild 72 n07397 (includeChild 80 n07398 (noneLeft _))))) (by decide +kernel)
theorem n07399 : Solved ⟨8,0x4124210c0a621907,1,0x101100000000000000000⟩ :=
  smaller 0x43765120 0x4365201 5 (by decide +kernel)
theorem n07400 : Solved ⟨8,0x4424210c0a621907,1,0x101000000000000000000⟩ :=
  smaller 0x43765120 0x4365201 5 (by decide +kernel)
theorem n07401 : Solved ⟨8,0x4824210c0a621907,1,0x100000000000000000000⟩ :=
  smaller 0x74365120 0x4365201 7 (by decide +kernel)
theorem n07402 : Solved ⟨8,0x5024210c0a621907,1,0x0⟩ :=
  fork (s:=⟨8,0x5024210c0a621907,1,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n07387 : Solved ⟨7,0x24210c0a621907,2,0x101120001010000000000⟩ :=
  fork (s:=⟨7,0x24210c0a621907,2,0x101120001010000000000⟩) (includeChild 40 n07388 (includeChild 48 n07394 (includeChild 65 n07399 (includeChild 68 n07400 (includeChild 72 n07401 (includeChild 80 n07402 (noneLeft _))))))) (by decide +kernel)
theorem n07405 : Solved ⟨9,0x413028210c0a621907,0,0x101100000000000000000⟩ :=
  identify 364 0xdcbafe9748365102 0x4261530 (by decide +kernel)
theorem n07406 : Solved ⟨9,0x443028210c0a621907,0,0x101000000000000000000⟩ :=
  identify 482 0xdcfeba9784356120 0x4621053 (by decide +kernel)
theorem n07407 : Solved ⟨9,0x483028210c0a621907,0,0x100000000000000000000⟩ :=
  overfull 3 (by decide +kernel)
theorem n07408 : Solved ⟨9,0x503028210c0a621907,0,0x0⟩ :=
  identify 649 0xfecb9da845736201 0x6204135 (by decide +kernel)
theorem n07404 : Solved ⟨8,0x3028210c0a621907,1,0x101120000000000000000⟩ :=
  fork (s:=⟨8,0x3028210c0a621907,1,0x101120000000000000000⟩) (includeChild 65 n07405 (includeChild 68 n07406 (includeChild 72 n07407 (includeChild 80 n07408 (noneLeft _))))) (by decide +kernel)
theorem n07410 : Solved ⟨9,0x444128210c0a621907,0,0x101000000000000000000⟩ :=
  smaller 0x658743210 0x5643210 6 (by decide +kernel)
theorem n07411 : Solved ⟨9,0x484128210c0a621907,0,0x100000000000000000000⟩ :=
  overfull 3 (by decide +kernel)
theorem n07412 : Solved ⟨9,0x504128210c0a621907,0,0x0⟩ :=
  identify 365 0xdcbae9f846537102 0x4251630 (by decide +kernel)
theorem n07409 : Solved ⟨8,0x4128210c0a621907,1,0x101100000000000000000⟩ :=
  fork (s:=⟨8,0x4128210c0a621907,1,0x101100000000000000000⟩) (includeChild 68 n07410 (includeChild 72 n07411 (includeChild 80 n07412 (noneLeft _)))) (by decide +kernel)
theorem n07414 : Solved ⟨9,0x484428210c0a621907,0,0x100000000000000000000⟩ :=
  overfull 3 (by decide +kernel)
theorem n07415 : Solved ⟨9,0x504428210c0a621907,0,0x0⟩ :=
  identify 369 0xdcbeaf9874563102 0x4251603 (by decide +kernel)
theorem n07413 : Solved ⟨8,0x4428210c0a621907,1,0x101000000000000000000⟩ :=
  fork (s:=⟨8,0x4428210c0a621907,1,0x101000000000000000000⟩) (includeChild 72 n07414 (includeChild 80 n07415 (noneLeft _))) (by decide +kernel)
theorem n07416 : Solved ⟨8,0x4828210c0a621907,1,0x100000000000000000000⟩ :=
  overfull 3 (by decide +kernel)
theorem n07417 : Solved ⟨8,0x5028210c0a621907,1,0x0⟩ :=
  fork (s:=⟨8,0x5028210c0a621907,1,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n07403 : Solved ⟨7,0x28210c0a621907,2,0x101120001000000000000⟩ :=
  fork (s:=⟨7,0x28210c0a621907,2,0x101120001000000000000⟩) (includeChild 48 n07404 (includeChild 65 n07409 (includeChild 68 n07413 (includeChild 72 n07416 (includeChild 80 n07417 (noneLeft _)))))) (by decide +kernel)
theorem n07420 : Solved ⟨9,0x444130210c0a621907,0,0x101000000000000000000⟩ :=
  smaller 0x658743210 0x5643210 6 (by decide +kernel)
theorem n07421 : Solved ⟨9,0x484130210c0a621907,0,0x100000000000000000000⟩ :=
  smaller 0x658743210 0x5643210 6 (by decide +kernel)
theorem n07422 : Solved ⟨9,0x504130210c0a621907,0,0x0⟩ :=
  identify 382 0xbadefc9468573012 0x2456310 (by decide +kernel)
theorem n07419 : Solved ⟨8,0x4130210c0a621907,1,0x101100000000000000000⟩ :=
  fork (s:=⟨8,0x4130210c0a621907,1,0x101100000000000000000⟩) (includeChild 68 n07420 (includeChild 72 n07421 (includeChild 80 n07422 (noneLeft _)))) (by decide +kernel)
theorem n07424 : Solved ⟨9,0x484430210c0a621907,0,0x100000000000000000000⟩ :=
  identify 389 0xdcbfae9674835102 0x4261503 (by decide +kernel)
theorem n07425 : Solved ⟨9,0x504430210c0a621907,0,0x0⟩ :=
  identify 618 0xbedcf9a476583021 0x2543601 (by decide +kernel)
theorem n07423 : Solved ⟨8,0x4430210c0a621907,1,0x101000000000000000000⟩ :=
  fork (s:=⟨8,0x4430210c0a621907,1,0x101000000000000000000⟩) (includeChild 72 n07424 (includeChild 80 n07425 (noneLeft _))) (by decide +kernel)
theorem n07427 : Solved ⟨9,0x504830210c0a621907,0,0x0⟩ :=
  identify 520 0xcbdfea9486753012 0x2465103 (by decide +kernel)
theorem n07426 : Solved ⟨8,0x4830210c0a621907,1,0x100000000000000000000⟩ :=
  fork (s:=⟨8,0x4830210c0a621907,1,0x100000000000000000000⟩) (includeChild 80 n07427 (noneLeft _)) (by decide +kernel)
theorem n07428 : Solved ⟨8,0x5030210c0a621907,1,0x0⟩ :=
  fork (s:=⟨8,0x5030210c0a621907,1,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n07418 : Solved ⟨7,0x30210c0a621907,2,0x101120000000000000000⟩ :=
  fork (s:=⟨7,0x30210c0a621907,2,0x101120000000000000000⟩) (includeChild 65 n07419 (includeChild 68 n07423 (includeChild 72 n07426 (includeChild 80 n07428 (noneLeft _))))) (by decide +kernel)
theorem n07430 : Solved ⟨8,0x4441210c0a621907,1,0x101000000000000000000⟩ :=
  smaller 0x57643210 0x5643210 6 (by decide +kernel)
theorem n07431 : Solved ⟨8,0x4841210c0a621907,1,0x100000000000000000000⟩ :=
  smaller 0x57643210 0x5643210 6 (by decide +kernel)
theorem n07432 : Solved ⟨8,0x5041210c0a621907,1,0x0⟩ :=
  smaller 0x57643210 0x5643210 6 (by decide +kernel)
theorem n07429 : Solved ⟨7,0x41210c0a621907,2,0x101100000000000000000⟩ :=
  fork (s:=⟨7,0x41210c0a621907,2,0x101100000000000000000⟩) (includeChild 68 n07430 (includeChild 72 n07431 (includeChild 80 n07432 (noneLeft _)))) (by decide +kernel)
theorem n07435 : Solved ⟨9,0x504844210c0a621907,0,0x0⟩ :=
  identify 464 0xdcfeba9856437120 0x4521063 (by decide +kernel)
theorem n07434 : Solved ⟨8,0x4844210c0a621907,1,0x100000000000000000000⟩ :=
  fork (s:=⟨8,0x4844210c0a621907,1,0x100000000000000000000⟩) (includeChild 80 n07435 (noneLeft _)) (by decide +kernel)
theorem n07436 : Solved ⟨8,0x5044210c0a621907,1,0x0⟩ :=
  fork (s:=⟨8,0x5044210c0a621907,1,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n07433 : Solved ⟨7,0x44210c0a621907,2,0x101000000000000000000⟩ :=
  fork (s:=⟨7,0x44210c0a621907,2,0x101000000000000000000⟩) (includeChild 72 n07434 (includeChild 80 n07436 (noneLeft _))) (by decide +kernel)
theorem n07438 : Solved ⟨8,0x5048210c0a621907,1,0x0⟩ :=
  fork (s:=⟨8,0x5048210c0a621907,1,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n07437 : Solved ⟨7,0x48210c0a621907,2,0x100000000000000000000⟩ :=
  fork (s:=⟨7,0x48210c0a621907,2,0x100000000000000000000⟩) (includeChild 80 n07438 (noneLeft _)) (by decide +kernel)
theorem n07439 : Solved ⟨7,0x50210c0a621907,2,0x0⟩ :=
  fork (s:=⟨7,0x50210c0a621907,2,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n07386 : Solved ⟨6,0x210c0a621907,3,0x101120001011000000000⟩ :=
  fork (s:=⟨6,0x210c0a621907,3,0x101120001011000000000⟩) (includeChild 36 n07387 (includeChild 40 n07403 (includeChild 48 n07418 (includeChild 65 n07429 (includeChild 68 n07433 (includeChild 72 n07437 (includeChild 80 n07439 (noneLeft _)))))))) (by decide +kernel)
theorem n07443 : Solved ⟨9,0x413028240c0a621907,0,0x101100000000000000000⟩ :=
  smaller 0x765843210 0x5643210 5 (by decide +kernel)
theorem n07444 : Solved ⟨9,0x443028240c0a621907,0,0x101000000000000000000⟩ :=
  identify 744 0xfedca9b873465210 0x6401325 (by decide +kernel)
theorem n07445 : Solved ⟨9,0x483028240c0a621907,0,0x100000000000000000000⟩ :=
  overfull 3 (by decide +kernel)
theorem n07446 : Solved ⟨9,0x503028240c0a621907,0,0x0⟩ :=
  identify 656 0xfea9cdb845736201 0x6024135 (by decide +kernel)
theorem n07442 : Solved ⟨8,0x3028240c0a621907,1,0x101120000000000000000⟩ :=
  fork (s:=⟨8,0x3028240c0a621907,1,0x101120000000000000000⟩) (includeChild 65 n07443 (includeChild 68 n07444 (includeChild 72 n07445 (includeChild 80 n07446 (noneLeft _))))) (by decide +kernel)
theorem n07447 : Solved ⟨8,0x4128240c0a621907,1,0x101100000000000000000⟩ :=
  smaller 0x65743210 0x5643210 5 (by decide +kernel)
theorem n07449 : Solved ⟨9,0x484428240c0a621907,0,0x100000000000000000000⟩ :=
  overfull 3 (by decide +kernel)
theorem n07450 : Solved ⟨9,0x504428240c0a621907,0,0x0⟩ :=
  identify 1018 0xdca9ebf856374102 0x4051623 (by decide +kernel)
theorem n07448 : Solved ⟨8,0x4428240c0a621907,1,0x101000000000000000000⟩ :=
  fork (s:=⟨8,0x4428240c0a621907,1,0x101000000000000000000⟩) (includeChild 72 n07449 (includeChild 80 n07450 (noneLeft _))) (by decide +kernel)
theorem n07451 : Solved ⟨8,0x4828240c0a621907,1,0x100000000000000000000⟩ :=
  overfull 3 (by decide +kernel)
theorem n07452 : Solved ⟨8,0x5028240c0a621907,1,0x0⟩ :=
  fork (s:=⟨8,0x5028240c0a621907,1,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n07441 : Solved ⟨7,0x28240c0a621907,2,0x101120001000000000000⟩ :=
  fork (s:=⟨7,0x28240c0a621907,2,0x101120001000000000000⟩) (includeChild 48 n07442 (includeChild 65 n07447 (includeChild 68 n07448 (includeChild 72 n07451 (includeChild 80 n07452 (noneLeft _)))))) (by decide +kernel)
theorem n07454 : Solved ⟨8,0x4130240c0a621907,1,0x101100000000000000000⟩ :=
  smaller 0x65743210 0x5643210 5 (by decide +kernel)
theorem n07456 : Solved ⟨9,0x484430240c0a621907,0,0x100000000000000000000⟩ :=
  smaller 0x658743210 0x5643210 6 (by decide +kernel)
theorem n07457 : Solved ⟨9,0x504430240c0a621907,0,0x0⟩ :=
  identify 798 0xa9efbcd658734012 0x561342 (by decide +kernel)
theorem n07455 : Solved ⟨8,0x4430240c0a621907,1,0x101000000000000000000⟩ :=
  fork (s:=⟨8,0x4430240c0a621907,1,0x101000000000000000000⟩) (includeChild 72 n07456 (includeChild 80 n07457 (noneLeft _))) (by decide +kernel)
theorem n07459 : Solved ⟨9,0x504830240c0a621907,0,0x0⟩ :=
  identify 792 0xa9fedcb876543102 0x654213 (by decide +kernel)
theorem n07458 : Solved ⟨8,0x4830240c0a621907,1,0x100000000000000000000⟩ :=
  fork (s:=⟨8,0x4830240c0a621907,1,0x100000000000000000000⟩) (includeChild 80 n07459 (noneLeft _)) (by decide +kernel)
theorem n07460 : Solved ⟨8,0x5030240c0a621907,1,0x0⟩ :=
  fork (s:=⟨8,0x5030240c0a621907,1,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n07453 : Solved ⟨7,0x30240c0a621907,2,0x101120000000000000000⟩ :=
  fork (s:=⟨7,0x30240c0a621907,2,0x101120000000000000000⟩) (includeChild 65 n07454 (includeChild 68 n07455 (includeChild 72 n07458 (includeChild 80 n07460 (noneLeft _))))) (by decide +kernel)
theorem n07461 : Solved ⟨7,0x41240c0a621907,2,0x101100000000000000000⟩ :=
  smaller 0x5643210 0x5643210 5 (by decide +kernel)
theorem n07463 : Solved ⟨8,0x4844240c0a621907,1,0x100000000000000000000⟩ :=
  smaller 0x57643210 0x5643210 6 (by decide +kernel)
theorem n07464 : Solved ⟨8,0x5044240c0a621907,1,0x0⟩ :=
  smaller 0x57643210 0x5643210 6 (by decide +kernel)
theorem n07462 : Solved ⟨7,0x44240c0a621907,2,0x101000000000000000000⟩ :=
  fork (s:=⟨7,0x44240c0a621907,2,0x101000000000000000000⟩) (includeChild 72 n07463 (includeChild 80 n07464 (noneLeft _))) (by decide +kernel)
theorem n07466 : Solved ⟨8,0x5048240c0a621907,1,0x0⟩ :=
  fork (s:=⟨8,0x5048240c0a621907,1,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n07465 : Solved ⟨7,0x48240c0a621907,2,0x100000000000000000000⟩ :=
  fork (s:=⟨7,0x48240c0a621907,2,0x100000000000000000000⟩) (includeChild 80 n07466 (noneLeft _)) (by decide +kernel)
theorem n07467 : Solved ⟨7,0x50240c0a621907,2,0x0⟩ :=
  fork (s:=⟨7,0x50240c0a621907,2,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n07440 : Solved ⟨6,0x240c0a621907,3,0x101120001010000000000⟩ :=
  fork (s:=⟨6,0x240c0a621907,3,0x101120001010000000000⟩) (includeChild 40 n07441 (includeChild 48 n07453 (includeChild 65 n07461 (includeChild 68 n07462 (includeChild 72 n07465 (includeChild 80 n07467 (noneLeft _))))))) (by decide +kernel)
theorem n07470 : Solved ⟨8,0x4130280c0a621907,1,0x101100000000000000000⟩ :=
  smaller 0x65743210 0x5643210 5 (by decide +kernel)
theorem n07471 : Solved ⟨8,0x4430280c0a621907,1,0x101000000000000000000⟩ :=
  smaller 0x65743210 0x5643210 5 (by decide +kernel)
theorem n07472 : Solved ⟨8,0x4830280c0a621907,1,0x100000000000000000000⟩ :=
  overfull 3 (by decide +kernel)
theorem n07473 : Solved ⟨8,0x5030280c0a621907,1,0x0⟩ :=
  fork (s:=⟨8,0x5030280c0a621907,1,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n07469 : Solved ⟨7,0x30280c0a621907,2,0x101120000000000000000⟩ :=
  fork (s:=⟨7,0x30280c0a621907,2,0x101120000000000000000⟩) (includeChild 65 n07470 (includeChild 68 n07471 (includeChild 72 n07472 (includeChild 80 n07473 (noneLeft _))))) (by decide +kernel)
theorem n07474 : Solved ⟨7,0x41280c0a621907,2,0x101100000000000000000⟩ :=
  smaller 0x5643210 0x5643210 5 (by decide +kernel)
theorem n07475 : Solved ⟨7,0x44280c0a621907,2,0x101000000000000000000⟩ :=
  smaller 0x5643210 0x5643210 5 (by decide +kernel)
theorem n07476 : Solved ⟨7,0x48280c0a621907,2,0x100000000000000000000⟩ :=
  overfull 3 (by decide +kernel)
theorem n07477 : Solved ⟨7,0x50280c0a621907,2,0x0⟩ :=
  fork (s:=⟨7,0x50280c0a621907,2,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n07468 : Solved ⟨6,0x280c0a621907,3,0x101120001000000000000⟩ :=
  fork (s:=⟨6,0x280c0a621907,3,0x101120001000000000000⟩) (includeChild 48 n07469 (includeChild 65 n07474 (includeChild 68 n07475 (includeChild 72 n07476 (includeChild 80 n07477 (noneLeft _)))))) (by decide +kernel)
theorem n07479 : Solved ⟨7,0x41300c0a621907,2,0x101100000000000000000⟩ :=
  smaller 0x5643210 0x5643210 5 (by decide +kernel)
theorem n07480 : Solved ⟨7,0x44300c0a621907,2,0x101000000000000000000⟩ :=
  smaller 0x5643210 0x5643210 5 (by decide +kernel)
theorem n07481 : Solved ⟨7,0x48300c0a621907,2,0x100000000000000000000⟩ :=
  smaller 0x5643210 0x5643210 5 (by decide +kernel)
theorem n07482 : Solved ⟨7,0x50300c0a621907,2,0x0⟩ :=
  fork (s:=⟨7,0x50300c0a621907,2,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n07478 : Solved ⟨6,0x300c0a621907,3,0x101120000000000000000⟩ :=
  fork (s:=⟨6,0x300c0a621907,3,0x101120000000000000000⟩) (includeChild 65 n07479 (includeChild 68 n07480 (includeChild 72 n07481 (includeChild 80 n07482 (noneLeft _))))) (by decide +kernel)
theorem n07483 : Solved ⟨6,0x410c0a621907,3,0x101100000000000000000⟩ :=
  smaller 0x543210 0x5643210 5 (by decide +kernel)
theorem n07484 : Solved ⟨6,0x440c0a621907,3,0x101000000000000000000⟩ :=
  smaller 0x543210 0x5643210 5 (by decide +kernel)
theorem n07485 : Solved ⟨6,0x480c0a621907,3,0x100000000000000000000⟩ :=
  smaller 0x543210 0x5643210 5 (by decide +kernel)
theorem n07486 : Solved ⟨6,0x500c0a621907,3,0x0⟩ :=
  smaller 0x543210 0x5643210 5 (by decide +kernel)
theorem n07224 : Solved ⟨5,0xc0a621907,4,0x101120001011200140000⟩ :=
  fork (s:=⟨5,0xc0a621907,4,0x101120001011200140000⟩) (includeChild 18 n07225 (includeChild 20 n07320 (includeChild 33 n07386 (includeChild 36 n07440 (includeChild 40 n07468 (includeChild 48 n07478 (includeChild 65 n07483 (includeChild 68 n07484 (includeChild 72 n07485 (includeChild 80 n07486 (noneLeft _))))))))))) (by decide +kernel)
theorem n07488 : Solved ⟨6,0x14120a621907,3,0x101120001011200000000⟩ :=
  smaller 0x354210 0x6534210 4 (by decide +kernel)
theorem n07490 : Solved ⟨7,0x2421120a621907,2,0x101120001010000000000⟩ :=
  smaller 0x4365120 0x4365201 4 (by decide +kernel)
theorem n07493 : Solved ⟨9,0x41302821120a621907,0,0x101100000000000000000⟩ :=
  identify 197 0xba9fedc874635021 0x2643501 (by decide +kernel)
theorem n07494 : Solved ⟨9,0x44302821120a621907,0,0x101000000000000000000⟩ :=
  identify 957 0xfebadc9874635201 0x6243051 (by decide +kernel)
theorem n07495 : Solved ⟨9,0x48302821120a621907,0,0x100000000000000000000⟩ :=
  identify 691 0xcbafed9874563021 0x2640351 (by decide +kernel)
theorem n07496 : Solved ⟨9,0x50302821120a621907,0,0x0⟩ :=
  smaller 0x867534210 0x6534210 8 (by decide +kernel)
theorem n07492 : Solved ⟨8,0x302821120a621907,1,0x101120000000000000000⟩ :=
  fork (s:=⟨8,0x302821120a621907,1,0x101120000000000000000⟩) (includeChild 65 n07493 (includeChild 68 n07494 (includeChild 72 n07495 (includeChild 80 n07496 (noneLeft _))))) (by decide +kernel)
theorem n07498 : Solved ⟨9,0x44412821120a621907,0,0x101000000000000000000⟩ :=
  smaller 0x658743210 0x5643210 6 (by decide +kernel)
theorem n07499 : Solved ⟨9,0x48412821120a621907,0,0x100000000000000000000⟩ :=
  smaller 0x486375120 0x4365201 7 (by decide +kernel)
theorem n07500 : Solved ⟨9,0x50412821120a621907,0,0x0⟩ :=
  identify 205 0xba9cfed638754012 0x2365410 (by decide +kernel)
theorem n07497 : Solved ⟨8,0x412821120a621907,1,0x101100000000000000000⟩ :=
  fork (s:=⟨8,0x412821120a621907,1,0x101100000000000000000⟩) (includeChild 68 n07498 (includeChild 72 n07499 (includeChild 80 n07500 (noneLeft _)))) (by decide +kernel)
theorem n07502 : Solved ⟨9,0x48442821120a621907,0,0x100000000000000000000⟩ :=
  identify 448 0xdcbaef9475683102 0x4256013 (by decide +kernel)
theorem n07503 : Solved ⟨9,0x50442821120a621907,0,0x0⟩ :=
  identify 354 0xbaedcf9765843021 0x2543601 (by decide +kernel)
theorem n07501 : Solved ⟨8,0x442821120a621907,1,0x101000000000000000000⟩ :=
  fork (s:=⟨8,0x442821120a621907,1,0x101000000000000000000⟩) (includeChild 72 n07502 (includeChild 80 n07503 (noneLeft _))) (by decide +kernel)
theorem n07505 : Solved ⟨9,0x50482821120a621907,0,0x0⟩ :=
  identify 416 0xcbadef9845673012 0x2456031 (by decide +kernel)
theorem n07504 : Solved ⟨8,0x482821120a621907,1,0x100000000000000000000⟩ :=
  fork (s:=⟨8,0x482821120a621907,1,0x100000000000000000000⟩) (includeChild 80 n07505 (noneLeft _)) (by decide +kernel)
theorem n07506 : Solved ⟨8,0x502821120a621907,1,0x0⟩ :=
  fork (s:=⟨8,0x502821120a621907,1,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n07491 : Solved ⟨7,0x2821120a621907,2,0x101120001000000000000⟩ :=
  fork (s:=⟨7,0x2821120a621907,2,0x101120001000000000000⟩) (includeChild 48 n07492 (includeChild 65 n07497 (includeChild 68 n07501 (includeChild 72 n07504 (includeChild 80 n07506 (noneLeft _)))))) (by decide +kernel)
theorem n07507 : Solved ⟨7,0x3021120a621907,2,0x101120000000000000000⟩ :=
  smaller 0x6534210 0x6534210 6 (by decide +kernel)
theorem n07509 : Solved ⟨8,0x444121120a621907,1,0x101000000000000000000⟩ :=
  smaller 0x57643210 0x5643210 6 (by decide +kernel)
theorem n07510 : Solved ⟨8,0x484121120a621907,1,0x100000000000000000000⟩ :=
  smaller 0x57643210 0x5643210 6 (by decide +kernel)
theorem n07511 : Solved ⟨8,0x504121120a621907,1,0x0⟩ :=
  smaller 0x57643210 0x5643210 6 (by decide +kernel)
theorem n07508 : Solved ⟨7,0x4121120a621907,2,0x101100000000000000000⟩ :=
  fork (s:=⟨7,0x4121120a621907,2,0x101100000000000000000⟩) (includeChild 68 n07509 (includeChild 72 n07510 (includeChild 80 n07511 (noneLeft _)))) (by decide +kernel)
theorem n07514 : Solved ⟨9,0x50484421120a621907,0,0x0⟩ :=
  identify 340 0xfebadc9568473201 0x5243061 (by decide +kernel)
theorem n07513 : Solved ⟨8,0x484421120a621907,1,0x100000000000000000000⟩ :=
  fork (s:=⟨8,0x484421120a621907,1,0x100000000000000000000⟩) (includeChild 80 n07514 (noneLeft _)) (by decide +kernel)
theorem n07515 : Solved ⟨8,0x504421120a621907,1,0x0⟩ :=
  smaller 0x76534210 0x6534210 7 (by decide +kernel)
theorem n07512 : Solved ⟨7,0x4421120a621907,2,0x101000000000000000000⟩ :=
  fork (s:=⟨7,0x4421120a621907,2,0x101000000000000000000⟩) (includeChild 72 n07513 (includeChild 80 n07515 (noneLeft _))) (by decide +kernel)
theorem n07517 : Solved ⟨8,0x504821120a621907,1,0x0⟩ :=
  fork (s:=⟨8,0x504821120a621907,1,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n07516 : Solved ⟨7,0x4821120a621907,2,0x100000000000000000000⟩ :=
  fork (s:=⟨7,0x4821120a621907,2,0x100000000000000000000⟩) (includeChild 80 n07517 (noneLeft _)) (by decide +kernel)
theorem n07518 : Solved ⟨7,0x5021120a621907,2,0x0⟩ :=
  smaller 0x6534210 0x6534210 6 (by decide +kernel)
theorem n07489 : Solved ⟨6,0x21120a621907,3,0x101120001011000000000⟩ :=
  fork (s:=⟨6,0x21120a621907,3,0x101120001011000000000⟩) (includeChild 36 n07490 (includeChild 40 n07491 (includeChild 48 n07507 (includeChild 65 n07508 (includeChild 68 n07512 (includeChild 72 n07516 (includeChild 80 n07518 (noneLeft _)))))))) (by decide +kernel)
theorem n07522 : Solved ⟨9,0x41302824120a621907,0,0x101100000000000000000⟩ :=
  smaller 0x765843210 0x5643210 5 (by decide +kernel)
theorem n07523 : Solved ⟨9,0x44302824120a621907,0,0x101000000000000000000⟩ :=
  identify 410 0xfea9dcb874635210 0x6043251 (by decide +kernel)
theorem n07524 : Solved ⟨9,0x48302824120a621907,0,0x100000000000000000000⟩ :=
  identify 395 0xfecba9d857463201 0x6204351 (by decide +kernel)
theorem n07525 : Solved ⟨9,0x50302824120a621907,0,0x0⟩ :=
  smaller 0x867534210 0x6534210 8 (by decide +kernel)
theorem n07521 : Solved ⟨8,0x302824120a621907,1,0x101120000000000000000⟩ :=
  fork (s:=⟨8,0x302824120a621907,1,0x101120000000000000000⟩) (includeChild 65 n07522 (includeChild 68 n07523 (includeChild 72 n07524 (includeChild 80 n07525 (noneLeft _))))) (by decide +kernel)
theorem n07526 : Solved ⟨8,0x412824120a621907,1,0x101100000000000000000⟩ :=
  smaller 0x65743210 0x5643210 5 (by decide +kernel)
theorem n07528 : Solved ⟨9,0x48442824120a621907,0,0x100000000000000000000⟩ :=
  identify 995 0xdca9feb478563102 0x4065213 (by decide +kernel)
theorem n07529 : Solved ⟨9,0x50442824120a621907,0,0x0⟩ :=
  identify 783 0xa9febcd785634012 0x652341 (by decide +kernel)
theorem n07527 : Solved ⟨8,0x442824120a621907,1,0x101000000000000000000⟩ :=
  fork (s:=⟨8,0x442824120a621907,1,0x101000000000000000000⟩) (includeChild 72 n07528 (includeChild 80 n07529 (noneLeft _))) (by decide +kernel)
theorem n07531 : Solved ⟨9,0x50482824120a621907,0,0x0⟩ :=
  identify 1017 0xcba9fde587463012 0x2064531 (by decide +kernel)
theorem n07530 : Solved ⟨8,0x482824120a621907,1,0x100000000000000000000⟩ :=
  fork (s:=⟨8,0x482824120a621907,1,0x100000000000000000000⟩) (includeChild 80 n07531 (noneLeft _)) (by decide +kernel)
theorem n07532 : Solved ⟨8,0x502824120a621907,1,0x0⟩ :=
  fork (s:=⟨8,0x502824120a621907,1,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n07520 : Solved ⟨7,0x2824120a621907,2,0x101120001000000000000⟩ :=
  fork (s:=⟨7,0x2824120a621907,2,0x101120001000000000000⟩) (includeChild 48 n07521 (includeChild 65 n07526 (includeChild 68 n07527 (includeChild 72 n07530 (includeChild 80 n07532 (noneLeft _)))))) (by decide +kernel)
theorem n07533 : Solved ⟨7,0x3024120a621907,2,0x101120000000000000000⟩ :=
  smaller 0x6534210 0x6534210 6 (by decide +kernel)
theorem n07534 : Solved ⟨7,0x4124120a621907,2,0x101100000000000000000⟩ :=
  smaller 0x5643210 0x5643210 5 (by decide +kernel)
theorem n07536 : Solved ⟨8,0x484424120a621907,1,0x100000000000000000000⟩ :=
  smaller 0x57643210 0x5643210 6 (by decide +kernel)
theorem n07537 : Solved ⟨8,0x504424120a621907,1,0x0⟩ :=
  smaller 0x57643210 0x5643210 6 (by decide +kernel)
theorem n07535 : Solved ⟨7,0x4424120a621907,2,0x101000000000000000000⟩ :=
  fork (s:=⟨7,0x4424120a621907,2,0x101000000000000000000⟩) (includeChild 72 n07536 (includeChild 80 n07537 (noneLeft _))) (by decide +kernel)
theorem n07539 : Solved ⟨8,0x504824120a621907,1,0x0⟩ :=
  fork (s:=⟨8,0x504824120a621907,1,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n07538 : Solved ⟨7,0x4824120a621907,2,0x100000000000000000000⟩ :=
  fork (s:=⟨7,0x4824120a621907,2,0x100000000000000000000⟩) (includeChild 80 n07539 (noneLeft _)) (by decide +kernel)
theorem n07540 : Solved ⟨7,0x5024120a621907,2,0x0⟩ :=
  smaller 0x6534210 0x6534210 6 (by decide +kernel)
theorem n07519 : Solved ⟨6,0x24120a621907,3,0x101120001010000000000⟩ :=
  fork (s:=⟨6,0x24120a621907,3,0x101120001010000000000⟩) (includeChild 40 n07520 (includeChild 48 n07533 (includeChild 65 n07534 (includeChild 68 n07535 (includeChild 72 n07538 (includeChild 80 n07540 (noneLeft _))))))) (by decide +kernel)
theorem n07543 : Solved ⟨8,0x413028120a621907,1,0x101100000000000000000⟩ :=
  smaller 0x65743210 0x5643210 5 (by decide +kernel)
theorem n07544 : Solved ⟨8,0x443028120a621907,1,0x101000000000000000000⟩ :=
  smaller 0x65743210 0x5643210 5 (by decide +kernel)
theorem n07546 : Solved ⟨9,0x50483028120a621907,0,0x0⟩ :=
  identify 975 0xdcba9fe876543012 0x2065431 (by decide +kernel)
theorem n07545 : Solved ⟨8,0x483028120a621907,1,0x100000000000000000000⟩ :=
  fork (s:=⟨8,0x483028120a621907,1,0x100000000000000000000⟩) (includeChild 80 n07546 (noneLeft _)) (by decide +kernel)
theorem n07547 : Solved ⟨8,0x503028120a621907,1,0x0⟩ :=
  smaller 0x75634210 0x6534210 7 (by decide +kernel)
theorem n07542 : Solved ⟨7,0x3028120a621907,2,0x101120000000000000000⟩ :=
  fork (s:=⟨7,0x3028120a621907,2,0x101120000000000000000⟩) (includeChild 65 n07543 (includeChild 68 n07544 (includeChild 72 n07545 (includeChild 80 n07547 (noneLeft _))))) (by decide +kernel)
theorem n07548 : Solved ⟨7,0x4128120a621907,2,0x101100000000000000000⟩ :=
  smaller 0x5643210 0x5643210 5 (by decide +kernel)
theorem n07549 : Solved ⟨7,0x4428120a621907,2,0x101000000000000000000⟩ :=
  smaller 0x5643210 0x5643210 5 (by decide +kernel)
theorem n07551 : Solved ⟨8,0x504828120a621907,1,0x0⟩ :=
  smaller 0x57643210 0x5643210 6 (by decide +kernel)
theorem n07550 : Solved ⟨7,0x4828120a621907,2,0x100000000000000000000⟩ :=
  fork (s:=⟨7,0x4828120a621907,2,0x100000000000000000000⟩) (includeChild 80 n07551 (noneLeft _)) (by decide +kernel)
theorem n07552 : Solved ⟨7,0x5028120a621907,2,0x0⟩ :=
  fork (s:=⟨7,0x5028120a621907,2,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n07541 : Solved ⟨6,0x28120a621907,3,0x101120001000000000000⟩ :=
  fork (s:=⟨6,0x28120a621907,3,0x101120001000000000000⟩) (includeChild 48 n07542 (includeChild 65 n07548 (includeChild 68 n07549 (includeChild 72 n07550 (includeChild 80 n07552 (noneLeft _)))))) (by decide +kernel)
theorem n07553 : Solved ⟨6,0x30120a621907,3,0x101120000000000000000⟩ :=
  smaller 0x534210 0x6534210 5 (by decide +kernel)
theorem n07554 : Solved ⟨6,0x41120a621907,3,0x101100000000000000000⟩ :=
  smaller 0x543210 0x5643210 5 (by decide +kernel)
theorem n07555 : Solved ⟨6,0x44120a621907,3,0x101000000000000000000⟩ :=
  smaller 0x543210 0x5643210 5 (by decide +kernel)
theorem n07556 : Solved ⟨6,0x48120a621907,3,0x100000000000000000000⟩ :=
  smaller 0x543210 0x5643210 5 (by decide +kernel)
theorem n07557 : Solved ⟨6,0x50120a621907,3,0x0⟩ :=
  smaller 0x543210 0x5643210 5 (by decide +kernel)
theorem n07487 : Solved ⟨5,0x120a621907,4,0x101120001011200100000⟩ :=
  fork (s:=⟨5,0x120a621907,4,0x101120001011200100000⟩) (includeChild 20 n07488 (includeChild 33 n07489 (includeChild 36 n07519 (includeChild 40 n07541 (includeChild 48 n07553 (includeChild 65 n07554 (includeChild 68 n07555 (includeChild 72 n07556 (includeChild 80 n07557 (noneLeft _)))))))))) (by decide +kernel)
theorem n07560 : Solved ⟨7,0x2421140a621907,2,0x101120001010000000000⟩ :=
  smaller 0x4365120 0x4365201 4 (by decide +kernel)
theorem n07563 : Solved ⟨9,0x41302821140a621907,0,0x101100000000000000000⟩ :=
  smaller 0x746385120 0x4365201 4 (by decide +kernel)
theorem n07564 : Solved ⟨9,0x44302821140a621907,0,0x101000000000000000000⟩ :=
  identify 408 0xfecd9ba836475210 0x6340215 (by decide +kernel)
theorem n07565 : Solved ⟨9,0x48302821140a621907,0,0x100000000000000000000⟩ :=
  identify 484 0xfecbd9a847536201 0x6240135 (by decide +kernel)
theorem n07566 : Solved ⟨9,0x50302821140a621907,0,0x0⟩ :=
  identify 469 0xfecbd9a843657201 0x6230145 (by decide +kernel)
theorem n07562 : Solved ⟨8,0x302821140a621907,1,0x101120000000000000000⟩ :=
  fork (s:=⟨8,0x302821140a621907,1,0x101120000000000000000⟩) (includeChild 65 n07563 (includeChild 68 n07564 (includeChild 72 n07565 (includeChild 80 n07566 (noneLeft _))))) (by decide +kernel)
theorem n07567 : Solved ⟨8,0x412821140a621907,1,0x101100000000000000000⟩ :=
  smaller 0x46375120 0x4365201 4 (by decide +kernel)
theorem n07569 : Solved ⟨9,0x48442821140a621907,0,0x100000000000000000000⟩ :=
  smaller 0x486375120 0x4365201 7 (by decide +kernel)
theorem n07570 : Solved ⟨9,0x50442821140a621907,0,0x0⟩ :=
  identify 617 0xbcefda9746358012 0x2356410 (by decide +kernel)
theorem n07568 : Solved ⟨8,0x442821140a621907,1,0x101000000000000000000⟩ :=
  fork (s:=⟨8,0x442821140a621907,1,0x101000000000000000000⟩) (includeChild 72 n07569 (includeChild 80 n07570 (noneLeft _))) (by decide +kernel)
theorem n07572 : Solved ⟨9,0x50482821140a621907,0,0x0⟩ :=
  identify 668 0xcbefd9a456873021 0x2564013 (by decide +kernel)
theorem n07571 : Solved ⟨8,0x482821140a621907,1,0x100000000000000000000⟩ :=
  fork (s:=⟨8,0x482821140a621907,1,0x100000000000000000000⟩) (includeChild 80 n07572 (noneLeft _)) (by decide +kernel)
theorem n07573 : Solved ⟨8,0x502821140a621907,1,0x0⟩ :=
  fork (s:=⟨8,0x502821140a621907,1,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n07561 : Solved ⟨7,0x2821140a621907,2,0x101120001000000000000⟩ :=
  fork (s:=⟨7,0x2821140a621907,2,0x101120001000000000000⟩) (includeChild 48 n07562 (includeChild 65 n07567 (includeChild 68 n07568 (includeChild 72 n07571 (includeChild 80 n07573 (noneLeft _)))))) (by decide +kernel)
theorem n07575 : Solved ⟨8,0x413021140a621907,1,0x101100000000000000000⟩ :=
  smaller 0x64375120 0x4365201 4 (by decide +kernel)
theorem n07577 : Solved ⟨9,0x48443021140a621907,0,0x100000000000000000000⟩ :=
  identify 614 0xbcefda9748365012 0x2356410 (by decide +kernel)
theorem n07578 : Solved ⟨9,0x50443021140a621907,0,0x0⟩ :=
  identify 357 0xdcbefa9374568102 0x3256104 (by decide +kernel)
theorem n07576 : Solved ⟨8,0x443021140a621907,1,0x101000000000000000000⟩ :=
  fork (s:=⟨8,0x443021140a621907,1,0x101000000000000000000⟩) (includeChild 72 n07577 (includeChild 80 n07578 (noneLeft _))) (by decide +kernel)
theorem n07580 : Solved ⟨9,0x50483021140a621907,0,0x0⟩ :=
  identify 510 0xcbdefa9473568012 0x2356104 (by decide +kernel)
theorem n07579 : Solved ⟨8,0x483021140a621907,1,0x100000000000000000000⟩ :=
  fork (s:=⟨8,0x483021140a621907,1,0x100000000000000000000⟩) (includeChild 80 n07580 (noneLeft _)) (by decide +kernel)
theorem n07581 : Solved ⟨8,0x503021140a621907,1,0x0⟩ :=
  fork (s:=⟨8,0x503021140a621907,1,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n07574 : Solved ⟨7,0x3021140a621907,2,0x101120000000000000000⟩ :=
  fork (s:=⟨7,0x3021140a621907,2,0x101120000000000000000⟩) (includeChild 65 n07575 (includeChild 68 n07576 (includeChild 72 n07579 (includeChild 80 n07581 (noneLeft _))))) (by decide +kernel)
theorem n07582 : Solved ⟨7,0x4121140a621907,2,0x101100000000000000000⟩ :=
  smaller 0x4365120 0x4365201 4 (by decide +kernel)
theorem n07584 : Solved ⟨8,0x484421140a621907,1,0x100000000000000000000⟩ :=
  smaller 0x47365120 0x4365201 6 (by decide +kernel)
theorem n07585 : Solved ⟨8,0x504421140a621907,1,0x0⟩ :=
  fork (s:=⟨8,0x504421140a621907,1,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n07583 : Solved ⟨7,0x4421140a621907,2,0x101000000000000000000⟩ :=
  fork (s:=⟨7,0x4421140a621907,2,0x101000000000000000000⟩) (includeChild 72 n07584 (includeChild 80 n07585 (noneLeft _))) (by decide +kernel)
theorem n07587 : Solved ⟨8,0x504821140a621907,1,0x0⟩ :=
  fork (s:=⟨8,0x504821140a621907,1,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n07586 : Solved ⟨7,0x4821140a621907,2,0x100000000000000000000⟩ :=
  fork (s:=⟨7,0x4821140a621907,2,0x100000000000000000000⟩) (includeChild 80 n07587 (noneLeft _)) (by decide +kernel)
theorem n07588 : Solved ⟨7,0x5021140a621907,2,0x0⟩ :=
  fork (s:=⟨7,0x5021140a621907,2,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n07559 : Solved ⟨6,0x21140a621907,3,0x101120001011000000000⟩ :=
  fork (s:=⟨6,0x21140a621907,3,0x101120001011000000000⟩) (includeChild 36 n07560 (includeChild 40 n07561 (includeChild 48 n07574 (includeChild 65 n07582 (includeChild 68 n07583 (includeChild 72 n07586 (includeChild 80 n07588 (noneLeft _)))))))) (by decide +kernel)
theorem n07592 : Solved ⟨9,0x41302824140a621907,0,0x101100000000000000000⟩ :=
  smaller 0x765843210 0x5643210 5 (by decide +kernel)
theorem n07593 : Solved ⟨9,0x44302824140a621907,0,0x101000000000000000000⟩ :=
  identify 502 0xfea9dcb847365210 0x6043125 (by decide +kernel)
theorem n07594 : Solved ⟨9,0x48302824140a621907,0,0x100000000000000000000⟩ :=
  identify 493 0xfea9dcb847536210 0x6042135 (by decide +kernel)
theorem n07595 : Solved ⟨9,0x50302824140a621907,0,0x0⟩ :=
  identify 492 0xfea9dcb836457210 0x6032145 (by decide +kernel)
theorem n07591 : Solved ⟨8,0x302824140a621907,1,0x101120000000000000000⟩ :=
  fork (s:=⟨8,0x302824140a621907,1,0x101120000000000000000⟩) (includeChild 65 n07592 (includeChild 68 n07593 (includeChild 72 n07594 (includeChild 80 n07595 (noneLeft _))))) (by decide +kernel)
theorem n07596 : Solved ⟨8,0x412824140a621907,1,0x101100000000000000000⟩ :=
  smaller 0x65743210 0x5643210 5 (by decide +kernel)
theorem n07598 : Solved ⟨9,0x48442824140a621907,0,0x100000000000000000000⟩ :=
  identify 996 0xdca9feb478563102 0x4065123 (by decide +kernel)
theorem n07599 : Solved ⟨9,0x50442824140a621907,0,0x0⟩ :=
  identify 799 0xa9efbdc658734012 0x561432 (by decide +kernel)
theorem n07597 : Solved ⟨8,0x442824140a621907,1,0x101000000000000000000⟩ :=
  fork (s:=⟨8,0x442824140a621907,1,0x101000000000000000000⟩) (includeChild 72 n07598 (includeChild 80 n07599 (noneLeft _))) (by decide +kernel)
theorem n07601 : Solved ⟨9,0x50482824140a621907,0,0x0⟩ :=
  identify 791 0xa9efdcb568743102 0x564213 (by decide +kernel)
theorem n07600 : Solved ⟨8,0x482824140a621907,1,0x100000000000000000000⟩ :=
  fork (s:=⟨8,0x482824140a621907,1,0x100000000000000000000⟩) (includeChild 80 n07601 (noneLeft _)) (by decide +kernel)
theorem n07602 : Solved ⟨8,0x502824140a621907,1,0x0⟩ :=
  fork (s:=⟨8,0x502824140a621907,1,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n07590 : Solved ⟨7,0x2824140a621907,2,0x101120001000000000000⟩ :=
  fork (s:=⟨7,0x2824140a621907,2,0x101120001000000000000⟩) (includeChild 48 n07591 (includeChild 65 n07596 (includeChild 68 n07597 (includeChild 72 n07600 (includeChild 80 n07602 (noneLeft _)))))) (by decide +kernel)
theorem n07604 : Solved ⟨8,0x413024140a621907,1,0x101100000000000000000⟩ :=
  smaller 0x65743210 0x5643210 5 (by decide +kernel)
theorem n07606 : Solved ⟨9,0x48443024140a621907,0,0x100000000000000000000⟩ :=
  smaller 0x658743210 0x5643210 6 (by decide +kernel)
theorem n07607 : Solved ⟨9,0x50443024140a621907,0,0x0⟩ :=
  identify 1015 0xdca9efb356784102 0x3056124 (by decide +kernel)
theorem n07605 : Solved ⟨8,0x443024140a621907,1,0x101000000000000000000⟩ :=
  fork (s:=⟨8,0x443024140a621907,1,0x101000000000000000000⟩) (includeChild 72 n07606 (includeChild 80 n07607 (noneLeft _))) (by decide +kernel)
theorem n07609 : Solved ⟨9,0x50483024140a621907,0,0x0⟩ :=
  identify 790 0xa9efdcb567834102 0x563214 (by decide +kernel)
theorem n07608 : Solved ⟨8,0x483024140a621907,1,0x100000000000000000000⟩ :=
  fork (s:=⟨8,0x483024140a621907,1,0x100000000000000000000⟩) (includeChild 80 n07609 (noneLeft _)) (by decide +kernel)
theorem n07610 : Solved ⟨8,0x503024140a621907,1,0x0⟩ :=
  fork (s:=⟨8,0x503024140a621907,1,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n07603 : Solved ⟨7,0x3024140a621907,2,0x101120000000000000000⟩ :=
  fork (s:=⟨7,0x3024140a621907,2,0x101120000000000000000⟩) (includeChild 65 n07604 (includeChild 68 n07605 (includeChild 72 n07608 (includeChild 80 n07610 (noneLeft _))))) (by decide +kernel)
theorem n07611 : Solved ⟨7,0x4124140a621907,2,0x101100000000000000000⟩ :=
  smaller 0x5643210 0x5643210 5 (by decide +kernel)
theorem n07613 : Solved ⟨8,0x484424140a621907,1,0x100000000000000000000⟩ :=
  smaller 0x57643210 0x5643210 6 (by decide +kernel)
theorem n07614 : Solved ⟨8,0x504424140a621907,1,0x0⟩ :=
  smaller 0x57643210 0x5643210 6 (by decide +kernel)
theorem n07612 : Solved ⟨7,0x4424140a621907,2,0x101000000000000000000⟩ :=
  fork (s:=⟨7,0x4424140a621907,2,0x101000000000000000000⟩) (includeChild 72 n07613 (includeChild 80 n07614 (noneLeft _))) (by decide +kernel)
theorem n07616 : Solved ⟨8,0x504824140a621907,1,0x0⟩ :=
  fork (s:=⟨8,0x504824140a621907,1,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n07615 : Solved ⟨7,0x4824140a621907,2,0x100000000000000000000⟩ :=
  fork (s:=⟨7,0x4824140a621907,2,0x100000000000000000000⟩) (includeChild 80 n07616 (noneLeft _)) (by decide +kernel)
theorem n07617 : Solved ⟨7,0x5024140a621907,2,0x0⟩ :=
  fork (s:=⟨7,0x5024140a621907,2,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n07589 : Solved ⟨6,0x24140a621907,3,0x101120001010000000000⟩ :=
  fork (s:=⟨6,0x24140a621907,3,0x101120001010000000000⟩) (includeChild 40 n07590 (includeChild 48 n07603 (includeChild 65 n07611 (includeChild 68 n07612 (includeChild 72 n07615 (includeChild 80 n07617 (noneLeft _))))))) (by decide +kernel)
theorem n07620 : Solved ⟨8,0x413028140a621907,1,0x101100000000000000000⟩ :=
  smaller 0x65743210 0x5643210 5 (by decide +kernel)
theorem n07621 : Solved ⟨8,0x443028140a621907,1,0x101000000000000000000⟩ :=
  smaller 0x65743210 0x5643210 5 (by decide +kernel)
theorem n07623 : Solved ⟨9,0x50483028140a621907,0,0x0⟩ :=
  identify 1065 0xdca9efb456783012 0x2056134 (by decide +kernel)
theorem n07622 : Solved ⟨8,0x483028140a621907,1,0x100000000000000000000⟩ :=
  fork (s:=⟨8,0x483028140a621907,1,0x100000000000000000000⟩) (includeChild 80 n07623 (noneLeft _)) (by decide +kernel)
theorem n07624 : Solved ⟨8,0x503028140a621907,1,0x0⟩ :=
  fork (s:=⟨8,0x503028140a621907,1,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n07619 : Solved ⟨7,0x3028140a621907,2,0x101120000000000000000⟩ :=
  fork (s:=⟨7,0x3028140a621907,2,0x101120000000000000000⟩) (includeChild 65 n07620 (includeChild 68 n07621 (includeChild 72 n07622 (includeChild 80 n07624 (noneLeft _))))) (by decide +kernel)
theorem n07625 : Solved ⟨7,0x4128140a621907,2,0x101100000000000000000⟩ :=
  smaller 0x5643210 0x5643210 5 (by decide +kernel)
theorem n07626 : Solved ⟨7,0x4428140a621907,2,0x101000000000000000000⟩ :=
  smaller 0x5643210 0x5643210 5 (by decide +kernel)
theorem n07628 : Solved ⟨8,0x504828140a621907,1,0x0⟩ :=
  smaller 0x57643210 0x5643210 6 (by decide +kernel)
theorem n07627 : Solved ⟨7,0x4828140a621907,2,0x100000000000000000000⟩ :=
  fork (s:=⟨7,0x4828140a621907,2,0x100000000000000000000⟩) (includeChild 80 n07628 (noneLeft _)) (by decide +kernel)
theorem n07629 : Solved ⟨7,0x5028140a621907,2,0x0⟩ :=
  fork (s:=⟨7,0x5028140a621907,2,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n07618 : Solved ⟨6,0x28140a621907,3,0x101120001000000000000⟩ :=
  fork (s:=⟨6,0x28140a621907,3,0x101120001000000000000⟩) (includeChild 48 n07619 (includeChild 65 n07625 (includeChild 68 n07626 (includeChild 72 n07627 (includeChild 80 n07629 (noneLeft _)))))) (by decide +kernel)
theorem n07631 : Solved ⟨7,0x4130140a621907,2,0x101100000000000000000⟩ :=
  smaller 0x5643210 0x5643210 5 (by decide +kernel)
theorem n07632 : Solved ⟨7,0x4430140a621907,2,0x101000000000000000000⟩ :=
  smaller 0x5643210 0x5643210 5 (by decide +kernel)
theorem n07633 : Solved ⟨7,0x4830140a621907,2,0x100000000000000000000⟩ :=
  smaller 0x5643210 0x5643210 5 (by decide +kernel)
theorem n07634 : Solved ⟨7,0x5030140a621907,2,0x0⟩ :=
  fork (s:=⟨7,0x5030140a621907,2,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n07630 : Solved ⟨6,0x30140a621907,3,0x101120000000000000000⟩ :=
  fork (s:=⟨6,0x30140a621907,3,0x101120000000000000000⟩) (includeChild 65 n07631 (includeChild 68 n07632 (includeChild 72 n07633 (includeChild 80 n07634 (noneLeft _))))) (by decide +kernel)
theorem n07635 : Solved ⟨6,0x41140a621907,3,0x101100000000000000000⟩ :=
  smaller 0x543210 0x5643210 5 (by decide +kernel)
theorem n07636 : Solved ⟨6,0x44140a621907,3,0x101000000000000000000⟩ :=
  smaller 0x543210 0x5643210 5 (by decide +kernel)
theorem n07637 : Solved ⟨6,0x48140a621907,3,0x100000000000000000000⟩ :=
  smaller 0x543210 0x5643210 5 (by decide +kernel)
theorem n07638 : Solved ⟨6,0x50140a621907,3,0x0⟩ :=
  smaller 0x543210 0x5643210 5 (by decide +kernel)
theorem n07558 : Solved ⟨5,0x140a621907,4,0x101120001011200000000⟩ :=
  fork (s:=⟨5,0x140a621907,4,0x101120001011200000000⟩) (includeChild 33 n07559 (includeChild 36 n07589 (includeChild 40 n07618 (includeChild 48 n07630 (includeChild 65 n07635 (includeChild 68 n07636 (includeChild 72 n07637 (includeChild 80 n07638 (noneLeft _))))))))) (by decide +kernel)
theorem n07640 : Solved ⟨6,0x24210a621907,3,0x101120001010000000000⟩ :=
  smaller 0x354120 0x4365201 4 (by decide +kernel)
theorem n07643 : Solved ⟨8,0x413028210a621907,1,0x101100000000000000000⟩ :=
  smaller 0x65374120 0x4365201 4 (by decide +kernel)
theorem n07644 : Solved ⟨8,0x443028210a621907,1,0x101000000000000000000⟩ :=
  smaller 0x65374120 0x4365201 4 (by decide +kernel)
theorem n07646 : Solved ⟨9,0x50483028210a621907,0,0x0⟩ :=
  identify 808 0xdcbefa9867345012 0x2461053 (by decide +kernel)
theorem n07645 : Solved ⟨8,0x483028210a621907,1,0x100000000000000000000⟩ :=
  fork (s:=⟨8,0x483028210a621907,1,0x100000000000000000000⟩) (includeChild 80 n07646 (noneLeft _)) (by decide +kernel)
theorem n07647 : Solved ⟨8,0x503028210a621907,1,0x0⟩ :=
  fork (s:=⟨8,0x503028210a621907,1,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n07642 : Solved ⟨7,0x3028210a621907,2,0x101120000000000000000⟩ :=
  fork (s:=⟨7,0x3028210a621907,2,0x101120000000000000000⟩) (includeChild 65 n07643 (includeChild 68 n07644 (includeChild 72 n07645 (includeChild 80 n07647 (noneLeft _))))) (by decide +kernel)
theorem n07648 : Solved ⟨7,0x4128210a621907,2,0x101100000000000000000⟩ :=
  smaller 0x5364120 0x4365201 4 (by decide +kernel)
theorem n07649 : Solved ⟨7,0x4428210a621907,2,0x101000000000000000000⟩ :=
  smaller 0x5364120 0x4365201 4 (by decide +kernel)
theorem n07650 : Solved ⟨7,0x4828210a621907,2,0x100000000000000000000⟩ :=
  smaller 0x6534120 0x4365201 6 (by decide +kernel)
theorem n07651 : Solved ⟨7,0x5028210a621907,2,0x0⟩ :=
  fork (s:=⟨7,0x5028210a621907,2,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n07641 : Solved ⟨6,0x28210a621907,3,0x101120001000000000000⟩ :=
  fork (s:=⟨6,0x28210a621907,3,0x101120001000000000000⟩) (includeChild 48 n07642 (includeChild 65 n07648 (includeChild 68 n07649 (includeChild 72 n07650 (includeChild 80 n07651 (noneLeft _)))))) (by decide +kernel)
theorem n07653 : Solved ⟨7,0x4130210a621907,2,0x101100000000000000000⟩ :=
  smaller 0x5364120 0x4365201 4 (by decide +kernel)
theorem n07654 : Solved ⟨7,0x4430210a621907,2,0x101000000000000000000⟩ :=
  smaller 0x5364120 0x4365201 4 (by decide +kernel)
theorem n07656 : Solved ⟨8,0x504830210a621907,1,0x0⟩ :=
  fork (s:=⟨8,0x504830210a621907,1,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n07655 : Solved ⟨7,0x4830210a621907,2,0x100000000000000000000⟩ :=
  fork (s:=⟨7,0x4830210a621907,2,0x100000000000000000000⟩) (includeChild 80 n07656 (noneLeft _)) (by decide +kernel)
theorem n07657 : Solved ⟨7,0x5030210a621907,2,0x0⟩ :=
  fork (s:=⟨7,0x5030210a621907,2,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n07652 : Solved ⟨6,0x30210a621907,3,0x101120000000000000000⟩ :=
  fork (s:=⟨6,0x30210a621907,3,0x101120000000000000000⟩) (includeChild 65 n07653 (includeChild 68 n07654 (includeChild 72 n07655 (includeChild 80 n07657 (noneLeft _))))) (by decide +kernel)
theorem n07658 : Solved ⟨6,0x41210a621907,3,0x101100000000000000000⟩ :=
  smaller 0x354120 0x4365201 4 (by decide +kernel)
theorem n07659 : Solved ⟨6,0x44210a621907,3,0x101000000000000000000⟩ :=
  smaller 0x354120 0x4365201 4 (by decide +kernel)
theorem n07660 : Solved ⟨6,0x48210a621907,3,0x100000000000000000000⟩ :=
  smaller 0x534120 0x4365201 5 (by decide +kernel)
theorem n07661 : Solved ⟨6,0x50210a621907,3,0x0⟩ :=
  fork (s:=⟨6,0x50210a621907,3,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n07639 : Solved ⟨5,0x210a621907,4,0x101120001011000000000⟩ :=
  fork (s:=⟨5,0x210a621907,4,0x101120001011000000000⟩) (includeChild 36 n07640 (includeChild 40 n07641 (includeChild 48 n07652 (includeChild 65 n07658 (includeChild 68 n07659 (includeChild 72 n07660 (includeChild 80 n07661 (noneLeft _)))))))) (by decide +kernel)
end Prism.Frontier
end

section
set_option genInjectivity false
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 16384
namespace Prism.Frontier
theorem n07665 : Solved ⟨8,0x413028240a621907,1,0x101100000000000000000⟩ :=
  smaller 0x65473210 0x5643210 4 (by decide +kernel)
theorem n07667 : Solved ⟨9,0x48443028240a621907,0,0x100000000000000000000⟩ :=
  identify 1007 0xeda9fcb678435102 0x4062153 (by decide +kernel)
theorem n07668 : Solved ⟨9,0x50443028240a621907,0,0x0⟩ :=
  identify 920 0xa9fdcbe783546102 0x632145 (by decide +kernel)
theorem n07666 : Solved ⟨8,0x443028240a621907,1,0x101000000000000000000⟩ :=
  fork (s:=⟨8,0x443028240a621907,1,0x101000000000000000000⟩) (includeChild 72 n07667 (includeChild 80 n07668 (noneLeft _))) (by decide +kernel)
theorem n07670 : Solved ⟨9,0x50483028240a621907,0,0x0⟩ :=
  identify 1069 0xdca9feb487635012 0x2064135 (by decide +kernel)
theorem n07669 : Solved ⟨8,0x483028240a621907,1,0x100000000000000000000⟩ :=
  fork (s:=⟨8,0x483028240a621907,1,0x100000000000000000000⟩) (includeChild 80 n07670 (noneLeft _)) (by decide +kernel)
theorem n07671 : Solved ⟨8,0x503028240a621907,1,0x0⟩ :=
  fork (s:=⟨8,0x503028240a621907,1,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n07664 : Solved ⟨7,0x3028240a621907,2,0x101120000000000000000⟩ :=
  fork (s:=⟨7,0x3028240a621907,2,0x101120000000000000000⟩) (includeChild 65 n07665 (includeChild 68 n07666 (includeChild 72 n07669 (includeChild 80 n07671 (noneLeft _))))) (by decide +kernel)
theorem n07672 : Solved ⟨7,0x4128240a621907,2,0x101100000000000000000⟩ :=
  smaller 0x5463210 0x5643210 4 (by decide +kernel)
theorem n07675 : Solved ⟨9,0x50484428240a621907,0,0x0⟩ :=
  smaller 0x548763210 0x5643210 6 (by decide +kernel)
theorem n07674 : Solved ⟨8,0x484428240a621907,1,0x100000000000000000000⟩ :=
  fork (s:=⟨8,0x484428240a621907,1,0x100000000000000000000⟩) (includeChild 80 n07675 (noneLeft _)) (by decide +kernel)
theorem n07676 : Solved ⟨8,0x504428240a621907,1,0x0⟩ :=
  fork (s:=⟨8,0x504428240a621907,1,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n07673 : Solved ⟨7,0x4428240a621907,2,0x101000000000000000000⟩ :=
  fork (s:=⟨7,0x4428240a621907,2,0x101000000000000000000⟩) (includeChild 72 n07674 (includeChild 80 n07676 (noneLeft _))) (by decide +kernel)
theorem n07678 : Solved ⟨8,0x504828240a621907,1,0x0⟩ :=
  fork (s:=⟨8,0x504828240a621907,1,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n07677 : Solved ⟨7,0x4828240a621907,2,0x100000000000000000000⟩ :=
  fork (s:=⟨7,0x4828240a621907,2,0x100000000000000000000⟩) (includeChild 80 n07678 (noneLeft _)) (by decide +kernel)
theorem n07679 : Solved ⟨7,0x5028240a621907,2,0x0⟩ :=
  fork (s:=⟨7,0x5028240a621907,2,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n07663 : Solved ⟨6,0x28240a621907,3,0x101120001000000000000⟩ :=
  fork (s:=⟨6,0x28240a621907,3,0x101120001000000000000⟩) (includeChild 48 n07664 (includeChild 65 n07672 (includeChild 68 n07673 (includeChild 72 n07677 (includeChild 80 n07679 (noneLeft _)))))) (by decide +kernel)
theorem n07681 : Solved ⟨7,0x4130240a621907,2,0x101100000000000000000⟩ :=
  smaller 0x5463210 0x5643210 4 (by decide +kernel)
theorem n07683 : Solved ⟨8,0x484430240a621907,1,0x100000000000000000000⟩ :=
  smaller 0x54763210 0x5643210 5 (by decide +kernel)
theorem n07684 : Solved ⟨8,0x504430240a621907,1,0x0⟩ :=
  fork (s:=⟨8,0x504430240a621907,1,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n07682 : Solved ⟨7,0x4430240a621907,2,0x101000000000000000000⟩ :=
  fork (s:=⟨7,0x4430240a621907,2,0x101000000000000000000⟩) (includeChild 72 n07683 (includeChild 80 n07684 (noneLeft _))) (by decide +kernel)
theorem n07686 : Solved ⟨8,0x504830240a621907,1,0x0⟩ :=
  fork (s:=⟨8,0x504830240a621907,1,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n07685 : Solved ⟨7,0x4830240a621907,2,0x100000000000000000000⟩ :=
  fork (s:=⟨7,0x4830240a621907,2,0x100000000000000000000⟩) (includeChild 80 n07686 (noneLeft _)) (by decide +kernel)
theorem n07687 : Solved ⟨7,0x5030240a621907,2,0x0⟩ :=
  fork (s:=⟨7,0x5030240a621907,2,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n07680 : Solved ⟨6,0x30240a621907,3,0x101120000000000000000⟩ :=
  fork (s:=⟨6,0x30240a621907,3,0x101120000000000000000⟩) (includeChild 65 n07681 (includeChild 68 n07682 (includeChild 72 n07685 (includeChild 80 n07687 (noneLeft _))))) (by decide +kernel)
theorem n07688 : Solved ⟨6,0x41240a621907,3,0x101100000000000000000⟩ :=
  smaller 0x453210 0x5643210 4 (by decide +kernel)
theorem n07690 : Solved ⟨7,0x4844240a621907,2,0x100000000000000000000⟩ :=
  smaller 0x4653210 0x5643210 5 (by decide +kernel)
theorem n07691 : Solved ⟨7,0x5044240a621907,2,0x0⟩ :=
  smaller 0x4653210 0x5643210 5 (by decide +kernel)
theorem n07689 : Solved ⟨6,0x44240a621907,3,0x101000000000000000000⟩ :=
  fork (s:=⟨6,0x44240a621907,3,0x101000000000000000000⟩) (includeChild 72 n07690 (includeChild 80 n07691 (noneLeft _))) (by decide +kernel)
theorem n07693 : Solved ⟨7,0x5048240a621907,2,0x0⟩ :=
  fork (s:=⟨7,0x5048240a621907,2,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n07692 : Solved ⟨6,0x48240a621907,3,0x100000000000000000000⟩ :=
  fork (s:=⟨6,0x48240a621907,3,0x100000000000000000000⟩) (includeChild 80 n07693 (noneLeft _)) (by decide +kernel)
theorem n07694 : Solved ⟨6,0x50240a621907,3,0x0⟩ :=
  fork (s:=⟨6,0x50240a621907,3,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n07662 : Solved ⟨5,0x240a621907,4,0x101120001010000000000⟩ :=
  fork (s:=⟨5,0x240a621907,4,0x101120001010000000000⟩) (includeChild 40 n07663 (includeChild 48 n07680 (includeChild 65 n07688 (includeChild 68 n07689 (includeChild 72 n07692 (includeChild 80 n07694 (noneLeft _))))))) (by decide +kernel)
theorem n07697 : Solved ⟨7,0x4130280a621907,2,0x101100000000000000000⟩ :=
  smaller 0x5463210 0x5643210 4 (by decide +kernel)
theorem n07698 : Solved ⟨7,0x4430280a621907,2,0x101000000000000000000⟩ :=
  smaller 0x5463210 0x5643210 4 (by decide +kernel)
theorem n07700 : Solved ⟨8,0x504830280a621907,1,0x0⟩ :=
  fork (s:=⟨8,0x504830280a621907,1,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n07699 : Solved ⟨7,0x4830280a621907,2,0x100000000000000000000⟩ :=
  fork (s:=⟨7,0x4830280a621907,2,0x100000000000000000000⟩) (includeChild 80 n07700 (noneLeft _)) (by decide +kernel)
theorem n07701 : Solved ⟨7,0x5030280a621907,2,0x0⟩ :=
  fork (s:=⟨7,0x5030280a621907,2,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n07696 : Solved ⟨6,0x30280a621907,3,0x101120000000000000000⟩ :=
  fork (s:=⟨6,0x30280a621907,3,0x101120000000000000000⟩) (includeChild 65 n07697 (includeChild 68 n07698 (includeChild 72 n07699 (includeChild 80 n07701 (noneLeft _))))) (by decide +kernel)
theorem n07702 : Solved ⟨6,0x41280a621907,3,0x101100000000000000000⟩ :=
  smaller 0x453210 0x5643210 4 (by decide +kernel)
theorem n07703 : Solved ⟨6,0x44280a621907,3,0x101000000000000000000⟩ :=
  smaller 0x453210 0x5643210 4 (by decide +kernel)
theorem n07705 : Solved ⟨7,0x5048280a621907,2,0x0⟩ :=
  smaller 0x4653210 0x5643210 5 (by decide +kernel)
theorem n07704 : Solved ⟨6,0x48280a621907,3,0x100000000000000000000⟩ :=
  fork (s:=⟨6,0x48280a621907,3,0x100000000000000000000⟩) (includeChild 80 n07705 (noneLeft _)) (by decide +kernel)
theorem n07706 : Solved ⟨6,0x50280a621907,3,0x0⟩ :=
  fork (s:=⟨6,0x50280a621907,3,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n07695 : Solved ⟨5,0x280a621907,4,0x101120001000000000000⟩ :=
  fork (s:=⟨5,0x280a621907,4,0x101120001000000000000⟩) (includeChild 48 n07696 (includeChild 65 n07702 (includeChild 68 n07703 (includeChild 72 n07704 (includeChild 80 n07706 (noneLeft _)))))) (by decide +kernel)
theorem n07708 : Solved ⟨6,0x41300a621907,3,0x101100000000000000000⟩ :=
  smaller 0x453210 0x5643210 4 (by decide +kernel)
theorem n07709 : Solved ⟨6,0x44300a621907,3,0x101000000000000000000⟩ :=
  smaller 0x453210 0x5643210 4 (by decide +kernel)
theorem n07710 : Solved ⟨6,0x48300a621907,3,0x100000000000000000000⟩ :=
  smaller 0x453210 0x5643210 4 (by decide +kernel)
theorem n07711 : Solved ⟨6,0x50300a621907,3,0x0⟩ :=
  fork (s:=⟨6,0x50300a621907,3,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n07707 : Solved ⟨5,0x300a621907,4,0x101120000000000000000⟩ :=
  fork (s:=⟨5,0x300a621907,4,0x101120000000000000000⟩) (includeChild 65 n07708 (includeChild 68 n07709 (includeChild 72 n07710 (includeChild 80 n07711 (noneLeft _))))) (by decide +kernel)
theorem n07712 : Solved ⟨5,0x410a621907,4,0x101100000000000000000⟩ :=
  smaller 0x43210 0x5643210 4 (by decide +kernel)
theorem n07713 : Solved ⟨5,0x440a621907,4,0x101000000000000000000⟩ :=
  smaller 0x43210 0x5643210 4 (by decide +kernel)
theorem n07714 : Solved ⟨5,0x480a621907,4,0x100000000000000000000⟩ :=
  smaller 0x43210 0x5643210 4 (by decide +kernel)
theorem n07715 : Solved ⟨5,0x500a621907,4,0x0⟩ :=
  smaller 0x43210 0x5643210 4 (by decide +kernel)
theorem n07717 : Solved ⟨5,0x120c621907,4,0x101120001011200100000⟩ :=
  smaller 0x34210 0x6534210 3 (by decide +kernel)
theorem n07719 : Solved ⟨6,0x21140c621907,3,0x101120001011000000000⟩ :=
  smaller 0x435120 0x4365201 3 (by decide +kernel)
theorem n07723 : Solved ⟨9,0x41302824140c621907,0,0x101100000000000000000⟩ :=
  smaller 0x765843210 0x5643210 5 (by decide +kernel)
theorem n07724 : Solved ⟨9,0x44302824140c621907,0,0x101000000000000000000⟩ :=
  overfull 2 (by decide +kernel)
theorem n07725 : Solved ⟨9,0x48302824140c621907,0,0x100000000000000000000⟩ :=
  identify 899 0xfea9cbd847356201 0x6014235 (by decide +kernel)
theorem n07726 : Solved ⟨9,0x50302824140c621907,0,0x0⟩ :=
  smaller 0x867534210 0x6534210 8 (by decide +kernel)
theorem n07722 : Solved ⟨8,0x302824140c621907,1,0x101120000000000000000⟩ :=
  fork (s:=⟨8,0x302824140c621907,1,0x101120000000000000000⟩) (includeChild 65 n07723 (includeChild 68 n07724 (includeChild 72 n07725 (includeChild 80 n07726 (noneLeft _))))) (by decide +kernel)
theorem n07727 : Solved ⟨8,0x412824140c621907,1,0x101100000000000000000⟩ :=
  smaller 0x65743210 0x5643210 5 (by decide +kernel)
theorem n07728 : Solved ⟨8,0x442824140c621907,1,0x101000000000000000000⟩ :=
  overfull 2 (by decide +kernel)
theorem n07730 : Solved ⟨9,0x50482824140c621907,0,0x0⟩ :=
  identify 1030 0xa9cbefd658743012 0x156432 (by decide +kernel)
theorem n07729 : Solved ⟨8,0x482824140c621907,1,0x100000000000000000000⟩ :=
  fork (s:=⟨8,0x482824140c621907,1,0x100000000000000000000⟩) (includeChild 80 n07730 (noneLeft _)) (by decide +kernel)
theorem n07731 : Solved ⟨8,0x502824140c621907,1,0x0⟩ :=
  fork (s:=⟨8,0x502824140c621907,1,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n07721 : Solved ⟨7,0x2824140c621907,2,0x101120001000000000000⟩ :=
  fork (s:=⟨7,0x2824140c621907,2,0x101120001000000000000⟩) (includeChild 48 n07722 (includeChild 65 n07727 (includeChild 68 n07728 (includeChild 72 n07729 (includeChild 80 n07731 (noneLeft _)))))) (by decide +kernel)
theorem n07732 : Solved ⟨7,0x3024140c621907,2,0x101120000000000000000⟩ :=
  smaller 0x6534210 0x6534210 6 (by decide +kernel)
theorem n07733 : Solved ⟨7,0x4124140c621907,2,0x101100000000000000000⟩ :=
  smaller 0x5643210 0x5643210 5 (by decide +kernel)
theorem n07734 : Solved ⟨7,0x4424140c621907,2,0x101000000000000000000⟩ :=
  overfull 2 (by decide +kernel)
theorem n07736 : Solved ⟨8,0x504824140c621907,1,0x0⟩ :=
  fork (s:=⟨8,0x504824140c621907,1,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n07735 : Solved ⟨7,0x4824140c621907,2,0x100000000000000000000⟩ :=
  fork (s:=⟨7,0x4824140c621907,2,0x100000000000000000000⟩) (includeChild 80 n07736 (noneLeft _)) (by decide +kernel)
theorem n07737 : Solved ⟨7,0x5024140c621907,2,0x0⟩ :=
  smaller 0x6534210 0x6534210 6 (by decide +kernel)
theorem n07720 : Solved ⟨6,0x24140c621907,3,0x101120001010000000000⟩ :=
  fork (s:=⟨6,0x24140c621907,3,0x101120001010000000000⟩) (includeChild 40 n07721 (includeChild 48 n07732 (includeChild 65 n07733 (includeChild 68 n07734 (includeChild 72 n07735 (includeChild 80 n07737 (noneLeft _))))))) (by decide +kernel)
theorem n07740 : Solved ⟨8,0x413028140c621907,1,0x101100000000000000000⟩ :=
  smaller 0x65743210 0x5643210 5 (by decide +kernel)
theorem n07741 : Solved ⟨8,0x443028140c621907,1,0x101000000000000000000⟩ :=
  smaller 0x65743210 0x5643210 5 (by decide +kernel)
theorem n07743 : Solved ⟨9,0x50483028140c621907,0,0x0⟩ :=
  identify 1073 0xa9cbfed785634012 0x165234 (by decide +kernel)
theorem n07742 : Solved ⟨8,0x483028140c621907,1,0x100000000000000000000⟩ :=
  fork (s:=⟨8,0x483028140c621907,1,0x100000000000000000000⟩) (includeChild 80 n07743 (noneLeft _)) (by decide +kernel)
theorem n07744 : Solved ⟨8,0x503028140c621907,1,0x0⟩ :=
  smaller 0x75634210 0x6534210 7 (by decide +kernel)
theorem n07739 : Solved ⟨7,0x3028140c621907,2,0x101120000000000000000⟩ :=
  fork (s:=⟨7,0x3028140c621907,2,0x101120000000000000000⟩) (includeChild 65 n07740 (includeChild 68 n07741 (includeChild 72 n07742 (includeChild 80 n07744 (noneLeft _))))) (by decide +kernel)
theorem n07745 : Solved ⟨7,0x4128140c621907,2,0x101100000000000000000⟩ :=
  smaller 0x5643210 0x5643210 5 (by decide +kernel)
theorem n07746 : Solved ⟨7,0x4428140c621907,2,0x101000000000000000000⟩ :=
  smaller 0x5643210 0x5643210 5 (by decide +kernel)
theorem n07748 : Solved ⟨8,0x504828140c621907,1,0x0⟩ :=
  smaller 0x57643210 0x5643210 6 (by decide +kernel)
theorem n07747 : Solved ⟨7,0x4828140c621907,2,0x100000000000000000000⟩ :=
  fork (s:=⟨7,0x4828140c621907,2,0x100000000000000000000⟩) (includeChild 80 n07748 (noneLeft _)) (by decide +kernel)
theorem n07749 : Solved ⟨7,0x5028140c621907,2,0x0⟩ :=
  fork (s:=⟨7,0x5028140c621907,2,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n07738 : Solved ⟨6,0x28140c621907,3,0x101120001000000000000⟩ :=
  fork (s:=⟨6,0x28140c621907,3,0x101120001000000000000⟩) (includeChild 48 n07739 (includeChild 65 n07745 (includeChild 68 n07746 (includeChild 72 n07747 (includeChild 80 n07749 (noneLeft _)))))) (by decide +kernel)
theorem n07750 : Solved ⟨6,0x30140c621907,3,0x101120000000000000000⟩ :=
  smaller 0x534210 0x6534210 5 (by decide +kernel)
theorem n07751 : Solved ⟨6,0x41140c621907,3,0x101100000000000000000⟩ :=
  smaller 0x543210 0x5643210 5 (by decide +kernel)
theorem n07752 : Solved ⟨6,0x44140c621907,3,0x101000000000000000000⟩ :=
  smaller 0x543210 0x5643210 5 (by decide +kernel)
theorem n07753 : Solved ⟨6,0x48140c621907,3,0x100000000000000000000⟩ :=
  smaller 0x543210 0x5643210 5 (by decide +kernel)
theorem n07754 : Solved ⟨6,0x50140c621907,3,0x0⟩ :=
  smaller 0x543210 0x5643210 5 (by decide +kernel)
theorem n07718 : Solved ⟨5,0x140c621907,4,0x101120001011200000000⟩ :=
  fork (s:=⟨5,0x140c621907,4,0x101120001011200000000⟩) (includeChild 33 n07719 (includeChild 36 n07720 (includeChild 40 n07738 (includeChild 48 n07750 (includeChild 65 n07751 (includeChild 68 n07752 (includeChild 72 n07753 (includeChild 80 n07754 (noneLeft _))))))))) (by decide +kernel)
theorem n07755 : Solved ⟨5,0x210c621907,4,0x101120001011000000000⟩ :=
  smaller 0x34120 0x4365201 3 (by decide +kernel)
theorem n07759 : Solved ⟨8,0x413028240c621907,1,0x101100000000000000000⟩ :=
  smaller 0x65473210 0x5643210 4 (by decide +kernel)
theorem n07760 : Solved ⟨8,0x443028240c621907,1,0x101000000000000000000⟩ :=
  smaller 0x65374120 0x4365201 4 (by decide +kernel)
theorem n07762 : Solved ⟨9,0x50483028240c621907,0,0x0⟩ :=
  identify 1076 0xcba9efd867345021 0x1046235 (by decide +kernel)
theorem n07761 : Solved ⟨8,0x483028240c621907,1,0x100000000000000000000⟩ :=
  fork (s:=⟨8,0x483028240c621907,1,0x100000000000000000000⟩) (includeChild 80 n07762 (noneLeft _)) (by decide +kernel)
theorem n07763 : Solved ⟨8,0x503028240c621907,1,0x0⟩ :=
  fork (s:=⟨8,0x503028240c621907,1,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n07758 : Solved ⟨7,0x3028240c621907,2,0x101120000000000000000⟩ :=
  fork (s:=⟨7,0x3028240c621907,2,0x101120000000000000000⟩) (includeChild 65 n07759 (includeChild 68 n07760 (includeChild 72 n07761 (includeChild 80 n07763 (noneLeft _))))) (by decide +kernel)
theorem n07764 : Solved ⟨7,0x4128240c621907,2,0x101100000000000000000⟩ :=
  smaller 0x5463210 0x5643210 4 (by decide +kernel)
theorem n07765 : Solved ⟨7,0x4428240c621907,2,0x101000000000000000000⟩ :=
  smaller 0x5364120 0x4365201 4 (by decide +kernel)
theorem n07766 : Solved ⟨7,0x4828240c621907,2,0x100000000000000000000⟩ :=
  smaller 0x6534120 0x4365201 6 (by decide +kernel)
theorem n07767 : Solved ⟨7,0x5028240c621907,2,0x0⟩ :=
  fork (s:=⟨7,0x5028240c621907,2,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n07757 : Solved ⟨6,0x28240c621907,3,0x101120001000000000000⟩ :=
  fork (s:=⟨6,0x28240c621907,3,0x101120001000000000000⟩) (includeChild 48 n07758 (includeChild 65 n07764 (includeChild 68 n07765 (includeChild 72 n07766 (includeChild 80 n07767 (noneLeft _)))))) (by decide +kernel)
theorem n07769 : Solved ⟨7,0x4130240c621907,2,0x101100000000000000000⟩ :=
  smaller 0x5463210 0x5643210 4 (by decide +kernel)
theorem n07770 : Solved ⟨7,0x4430240c621907,2,0x101000000000000000000⟩ :=
  smaller 0x5364120 0x4365201 4 (by decide +kernel)
theorem n07772 : Solved ⟨8,0x504830240c621907,1,0x0⟩ :=
  fork (s:=⟨8,0x504830240c621907,1,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n07771 : Solved ⟨7,0x4830240c621907,2,0x100000000000000000000⟩ :=
  fork (s:=⟨7,0x4830240c621907,2,0x100000000000000000000⟩) (includeChild 80 n07772 (noneLeft _)) (by decide +kernel)
theorem n07773 : Solved ⟨7,0x5030240c621907,2,0x0⟩ :=
  fork (s:=⟨7,0x5030240c621907,2,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n07768 : Solved ⟨6,0x30240c621907,3,0x101120000000000000000⟩ :=
  fork (s:=⟨6,0x30240c621907,3,0x101120000000000000000⟩) (includeChild 65 n07769 (includeChild 68 n07770 (includeChild 72 n07771 (includeChild 80 n07773 (noneLeft _))))) (by decide +kernel)
theorem n07774 : Solved ⟨6,0x41240c621907,3,0x101100000000000000000⟩ :=
  smaller 0x453210 0x5643210 4 (by decide +kernel)
theorem n07775 : Solved ⟨6,0x44240c621907,3,0x101000000000000000000⟩ :=
  smaller 0x354120 0x4365201 4 (by decide +kernel)
theorem n07776 : Solved ⟨6,0x48240c621907,3,0x100000000000000000000⟩ :=
  smaller 0x534120 0x4365201 5 (by decide +kernel)
theorem n07777 : Solved ⟨6,0x50240c621907,3,0x0⟩ :=
  fork (s:=⟨6,0x50240c621907,3,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n07756 : Solved ⟨5,0x240c621907,4,0x101120001010000000000⟩ :=
  fork (s:=⟨5,0x240c621907,4,0x101120001010000000000⟩) (includeChild 40 n07757 (includeChild 48 n07768 (includeChild 65 n07774 (includeChild 68 n07775 (includeChild 72 n07776 (includeChild 80 n07777 (noneLeft _))))))) (by decide +kernel)
theorem n07780 : Solved ⟨7,0x4130280c621907,2,0x101100000000000000000⟩ :=
  smaller 0x5463210 0x5643210 4 (by decide +kernel)
theorem n07781 : Solved ⟨7,0x4430280c621907,2,0x101000000000000000000⟩ :=
  smaller 0x5463210 0x5643210 4 (by decide +kernel)
theorem n07783 : Solved ⟨8,0x504830280c621907,1,0x0⟩ :=
  fork (s:=⟨8,0x504830280c621907,1,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n07782 : Solved ⟨7,0x4830280c621907,2,0x100000000000000000000⟩ :=
  fork (s:=⟨7,0x4830280c621907,2,0x100000000000000000000⟩) (includeChild 80 n07783 (noneLeft _)) (by decide +kernel)
theorem n07784 : Solved ⟨7,0x5030280c621907,2,0x0⟩ :=
  fork (s:=⟨7,0x5030280c621907,2,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n07779 : Solved ⟨6,0x30280c621907,3,0x101120000000000000000⟩ :=
  fork (s:=⟨6,0x30280c621907,3,0x101120000000000000000⟩) (includeChild 65 n07780 (includeChild 68 n07781 (includeChild 72 n07782 (includeChild 80 n07784 (noneLeft _))))) (by decide +kernel)
theorem n07785 : Solved ⟨6,0x41280c621907,3,0x101100000000000000000⟩ :=
  smaller 0x453210 0x5643210 4 (by decide +kernel)
theorem n07786 : Solved ⟨6,0x44280c621907,3,0x101000000000000000000⟩ :=
  smaller 0x453210 0x5643210 4 (by decide +kernel)
theorem n07788 : Solved ⟨7,0x5048280c621907,2,0x0⟩ :=
  smaller 0x4653210 0x5643210 5 (by decide +kernel)
theorem n07787 : Solved ⟨6,0x48280c621907,3,0x100000000000000000000⟩ :=
  fork (s:=⟨6,0x48280c621907,3,0x100000000000000000000⟩) (includeChild 80 n07788 (noneLeft _)) (by decide +kernel)
theorem n07789 : Solved ⟨6,0x50280c621907,3,0x0⟩ :=
  fork (s:=⟨6,0x50280c621907,3,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n07778 : Solved ⟨5,0x280c621907,4,0x101120001000000000000⟩ :=
  fork (s:=⟨5,0x280c621907,4,0x101120001000000000000⟩) (includeChild 48 n07779 (includeChild 65 n07785 (includeChild 68 n07786 (includeChild 72 n07787 (includeChild 80 n07789 (noneLeft _)))))) (by decide +kernel)
theorem n07791 : Solved ⟨6,0x41300c621907,3,0x101100000000000000000⟩ :=
  smaller 0x453210 0x5643210 4 (by decide +kernel)
theorem n07792 : Solved ⟨6,0x44300c621907,3,0x101000000000000000000⟩ :=
  smaller 0x453210 0x5643210 4 (by decide +kernel)
theorem n07793 : Solved ⟨6,0x48300c621907,3,0x100000000000000000000⟩ :=
  smaller 0x453210 0x5643210 4 (by decide +kernel)
theorem n07794 : Solved ⟨6,0x50300c621907,3,0x0⟩ :=
  fork (s:=⟨6,0x50300c621907,3,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n07790 : Solved ⟨5,0x300c621907,4,0x101120000000000000000⟩ :=
  fork (s:=⟨5,0x300c621907,4,0x101120000000000000000⟩) (includeChild 65 n07791 (includeChild 68 n07792 (includeChild 72 n07793 (includeChild 80 n07794 (noneLeft _))))) (by decide +kernel)
theorem n07795 : Solved ⟨5,0x410c621907,4,0x101100000000000000000⟩ :=
  smaller 0x43210 0x5643210 4 (by decide +kernel)
theorem n07796 : Solved ⟨5,0x440c621907,4,0x101000000000000000000⟩ :=
  smaller 0x43210 0x5643210 4 (by decide +kernel)
theorem n07797 : Solved ⟨5,0x480c621907,4,0x100000000000000000000⟩ :=
  smaller 0x43210 0x5643210 4 (by decide +kernel)
theorem n07798 : Solved ⟨5,0x500c621907,4,0x0⟩ :=
  smaller 0x43210 0x5643210 4 (by decide +kernel)
theorem n07716 : Solved ⟨4,0xc621907,5,0x101120001011200140000⟩ :=
  fork (s:=⟨4,0xc621907,5,0x101120001011200140000⟩) (includeChild 18 n07717 (includeChild 20 n07718 (includeChild 33 n07755 (includeChild 36 n07756 (includeChild 40 n07778 (includeChild 48 n07790 (includeChild 65 n07795 (includeChild 68 n07796 (includeChild 72 n07797 (includeChild 80 n07798 (noneLeft _))))))))))) (by decide +kernel)
theorem n07799 : Solved ⟨4,0x12621907,5,0x101120001011200100000⟩ :=
  smaller 0x3210 0x6534210 3 (by decide +kernel)
theorem n07800 : Solved ⟨4,0x14621907,5,0x101120001011200000000⟩ :=
  smaller 0x3210 0x6534210 3 (by decide +kernel)
theorem n07801 : Solved ⟨4,0x21621907,5,0x101120001011000000000⟩ :=
  smaller 0x3120 0x4365201 3 (by decide +kernel)
theorem n07802 : Solved ⟨4,0x24621907,5,0x101120001010000000000⟩ :=
  smaller 0x3120 0x4365201 3 (by decide +kernel)
theorem n07805 : Solved ⟨6,0x413028621907,3,0x101100000000000000000⟩ :=
  smaller 0x435210 0x5643210 3 (by decide +kernel)
theorem n07806 : Solved ⟨6,0x443028621907,3,0x101000000000000000000⟩ :=
  smaller 0x435210 0x5643210 3 (by decide +kernel)
theorem n07808 : Solved ⟨7,0x50483028621907,2,0x0⟩ :=
  fork (s:=⟨7,0x50483028621907,2,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n07807 : Solved ⟨6,0x483028621907,3,0x100000000000000000000⟩ :=
  fork (s:=⟨6,0x483028621907,3,0x100000000000000000000⟩) (includeChild 80 n07808 (noneLeft _)) (by decide +kernel)
theorem n07809 : Solved ⟨6,0x503028621907,3,0x0⟩ :=
  smaller 0x534210 0x6534210 5 (by decide +kernel)
theorem n07804 : Solved ⟨5,0x3028621907,4,0x101120000000000000000⟩ :=
  fork (s:=⟨5,0x3028621907,4,0x101120000000000000000⟩) (includeChild 65 n07805 (includeChild 68 n07806 (includeChild 72 n07807 (includeChild 80 n07809 (noneLeft _))))) (by decide +kernel)
theorem n07810 : Solved ⟨5,0x4128621907,4,0x101100000000000000000⟩ :=
  smaller 0x34210 0x5643210 3 (by decide +kernel)
theorem n07811 : Solved ⟨5,0x4428621907,4,0x101000000000000000000⟩ :=
  smaller 0x34210 0x5643210 3 (by decide +kernel)
theorem n07812 : Solved ⟨5,0x4828621907,4,0x100000000000000000000⟩ :=
  smaller 0x43120 0x4365201 4 (by decide +kernel)
theorem n07813 : Solved ⟨5,0x5028621907,4,0x0⟩ :=
  fork (s:=⟨5,0x5028621907,4,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n07803 : Solved ⟨4,0x28621907,5,0x101120001000000000000⟩ :=
  fork (s:=⟨4,0x28621907,5,0x101120001000000000000⟩) (includeChild 48 n07804 (includeChild 65 n07810 (includeChild 68 n07811 (includeChild 72 n07812 (includeChild 80 n07813 (noneLeft _)))))) (by decide +kernel)
theorem n07814 : Solved ⟨4,0x30621907,5,0x101120000000000000000⟩ :=
  smaller 0x3210 0x6534210 3 (by decide +kernel)
theorem n07815 : Solved ⟨4,0x41621907,5,0x101100000000000000000⟩ :=
  smaller 0x3210 0x5643210 3 (by decide +kernel)
theorem n07816 : Solved ⟨4,0x44621907,5,0x101000000000000000000⟩ :=
  smaller 0x3210 0x5643210 3 (by decide +kernel)
theorem n07817 : Solved ⟨4,0x48621907,5,0x100000000000000000000⟩ :=
  smaller 0x3210 0x5643210 3 (by decide +kernel)
theorem n07818 : Solved ⟨4,0x50621907,5,0x0⟩ :=
  smaller 0x3210 0x5643210 3 (by decide +kernel)
theorem n07819 : Solved ⟨3,0x641907,6,0x101060001010600141400⟩ :=
  smaller 0x210 0x6543120 2 (by decide +kernel)
theorem n07820 : Solved ⟨3,0x681907,6,0x100160001001600141400⟩ :=
  smaller 0x201 0x6521430 2 (by decide +kernel)
theorem n07821 : Solved ⟨3,0x701907,6,0x1160000011600141400⟩ :=
  smaller 0x210 0x6534210 2 (by decide +kernel)
theorem n07822 : Solved ⟨2,0x1a07,8,0x10117001313160013131600121200⟩ :=
  smaller 0x10 0x6543201 1 (by decide +kernel)
theorem n07823 : Solved ⟨2,0x1c07,8,0x10117000707160007071600060600⟩ :=
  smaller 0x10 0x6543120 1 (by decide +kernel)
theorem n07824 : Solved ⟨2,0x2107,9,0x1000101160001011400000000⟩ :=
  smaller 0x10 0x6453210 1 (by decide +kernel)
theorem n07825 : Solved ⟨2,0x2207,9,0x1000101160001011000000000⟩ :=
  smaller 0x10 0x6453210 1 (by decide +kernel)
theorem n07826 : Solved ⟨2,0x2407,9,0x1000101160001010000000000⟩ :=
  smaller 0x10 0x6453210 1 (by decide +kernel)
theorem n07827 : Solved ⟨2,0x2807,9,0x1000101160001000000000000⟩ :=
  smaller 0x10 0x6453210 1 (by decide +kernel)
theorem n07828 : Solved ⟨2,0x2907,8,0x10015011715160015001401161400⟩ :=
  smaller 0x10 0x6453210 1 (by decide +kernel)
theorem n07829 : Solved ⟨2,0x2a07,8,0x10013011713160013001201161200⟩ :=
  smaller 0x10 0x6453210 1 (by decide +kernel)
theorem n07830 : Solved ⟨2,0x2c07,8,0x10007011707160007000601160600⟩ :=
  smaller 0x10 0x6453210 1 (by decide +kernel)
theorem n07831 : Solved ⟨2,0x3007,9,0x1000101160000000000000000⟩ :=
  smaller 0x10 0x6534210 1 (by decide +kernel)
theorem n07832 : Solved ⟨2,0x3107,8,0x115011517160000011401141600⟩ :=
  smaller 0x10 0x6534210 1 (by decide +kernel)
theorem n07833 : Solved ⟨2,0x3207,8,0x113011317160000011201121600⟩ :=
  smaller 0x10 0x6534210 1 (by decide +kernel)
theorem n07834 : Solved ⟨2,0x3407,8,0x107010717160000010601061600⟩ :=
  smaller 0x10 0x6534210 1 (by decide +kernel)
theorem n07843 : Solved ⟨10,0x22211412110c0a093807,0,0x1000101160000001000000000⟩ :=
  identify 3 0xfedcab4798326501 0x6253410 (by decide +kernel)
theorem n07844 : Solved ⟨10,0x24211412110c0a093807,0,0x1000101160000000000000000⟩ :=
  smaller 0x9867534210 0x6543120 9 (by decide +kernel)
theorem n07845 : Solved ⟨10,0x41211412110c0a093807,0,0x1000101140000000000000000⟩ :=
  overfull 0 (by decide +kernel)
theorem n07846 : Solved ⟨10,0x42211412110c0a093807,0,0x1000101100000000000000000⟩ :=
  identify 26 0xfedcba9874526310 0x6520431 (by decide +kernel)
theorem n07847 : Solved ⟨10,0x44211412110c0a093807,0,0x1000101000000000000000000⟩ :=
  smaller 0x9867534210 0x6543120 9 (by decide +kernel)
theorem n07848 : Solved ⟨10,0x48211412110c0a093807,0,0x1000100000000000000000000⟩ :=
  overfull 3 (by decide +kernel)
theorem n07849 : Solved ⟨10,0x50211412110c0a093807,0,0x1000000000000000000000000⟩ :=
  overfull 4 (by decide +kernel)
theorem n07850 : Solved ⟨10,0x60211412110c0a093807,0,0x0⟩ :=
  identify 537 0xfedbac9746385201 0x6215430 (by decide +kernel)
theorem n07842 : Solved ⟨9,0x211412110c0a093807,1,0x1000101160000001400000000⟩ :=
  fork (s:=⟨9,0x211412110c0a093807,1,0x1000101160000001400000000⟩) (includeChild 34 n07843 (includeChild 36 n07844 (includeChild 65 n07845 (includeChild 66 n07846 (includeChild 68 n07847 (includeChild 72 n07848 (includeChild 80 n07849 (includeChild 96 n07850 (noneLeft _))))))))) (by decide +kernel)
theorem n07851 : Solved ⟨9,0x221412110c0a093807,1,0x1000101160000001000000000⟩ :=
  smaller 0x875642310 0x6543201 8 (by decide +kernel)
theorem n07852 : Solved ⟨9,0x241412110c0a093807,1,0x1000101160000000000000000⟩ :=
  smaller 0x867534210 0x6543120 8 (by decide +kernel)
theorem n07854 : Solved ⟨10,0x42411412110c0a093807,0,0x1000101100000000000000000⟩ :=
  identify 200 0xdcbfea9847362510 0x5621034 (by decide +kernel)
theorem n07855 : Solved ⟨10,0x44411412110c0a093807,0,0x1000101000000000000000000⟩ :=
  smaller 0x9867534210 0x6543120 9 (by decide +kernel)
theorem n07856 : Solved ⟨10,0x48411412110c0a093807,0,0x1000100000000000000000000⟩ :=
  overfull 3 (by decide +kernel)
theorem n07857 : Solved ⟨10,0x50411412110c0a093807,0,0x1000000000000000000000000⟩ :=
  overfull 4 (by decide +kernel)
theorem n07858 : Solved ⟨10,0x60411412110c0a093807,0,0x0⟩ :=
  identify 952 0xfedcba9874635210 0x6521430 (by decide +kernel)
theorem n07853 : Solved ⟨9,0x411412110c0a093807,1,0x1000101140000000000000000⟩ :=
  fork (s:=⟨9,0x411412110c0a093807,1,0x1000101140000000000000000⟩) (includeChild 66 n07854 (includeChild 68 n07855 (includeChild 72 n07856 (includeChild 80 n07857 (includeChild 96 n07858 (noneLeft _)))))) (by decide +kernel)
theorem n07859 : Solved ⟨9,0x421412110c0a093807,1,0x1000101100000000000000000⟩ :=
  smaller 0x875642310 0x6543201 8 (by decide +kernel)
theorem n07860 : Solved ⟨9,0x441412110c0a093807,1,0x1000101000000000000000000⟩ :=
  smaller 0x867534210 0x6543120 8 (by decide +kernel)
theorem n07861 : Solved ⟨9,0x481412110c0a093807,1,0x1000100000000000000000000⟩ :=
  overfull 3 (by decide +kernel)
theorem n07862 : Solved ⟨9,0x501412110c0a093807,1,0x1000000000000000000000000⟩ :=
  overfull 4 (by decide +kernel)
theorem n07863 : Solved ⟨9,0x601412110c0a093807,1,0x0⟩ :=
  fork (s:=⟨9,0x601412110c0a093807,1,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n07841 : Solved ⟨8,0x1412110c0a093807,2,0x1000101160000001600000000⟩ :=
  fork (s:=⟨8,0x1412110c0a093807,2,0x1000101160000001600000000⟩) (includeChild 33 n07842 (includeChild 34 n07851 (includeChild 36 n07852 (includeChild 65 n07853 (includeChild 66 n07859 (includeChild 68 n07860 (includeChild 72 n07861 (includeChild 80 n07862 (includeChild 96 n07863 (noneLeft _)))))))))) (by decide +kernel)
theorem n07865 : Solved ⟨9,0x222112110c0a093807,1,0x1000101160000001000000000⟩ :=
  smaller 0x486375201 0x6210543 7 (by decide +kernel)
theorem n07867 : Solved ⟨10,0x41242112110c0a093807,0,0x1000101140000000000000000⟩ :=
  overfull 0 (by decide +kernel)
theorem n07868 : Solved ⟨10,0x42242112110c0a093807,0,0x1000101100000000000000000⟩ :=
  identify 22 0xfedabc9845672301 0x6245301 (by decide +kernel)
theorem n07869 : Solved ⟨10,0x44242112110c0a093807,0,0x1000101000000000000000000⟩ :=
  smaller 0x9658734210 0x6453120 9 (by decide +kernel)
theorem n07870 : Solved ⟨10,0x48242112110c0a093807,0,0x1000100000000000000000000⟩ :=
  overfull 3 (by decide +kernel)
theorem n07871 : Solved ⟨10,0x50242112110c0a093807,0,0x1000000000000000000000000⟩ :=
  smaller 0x9846375201 0x6210543 9 (by decide +kernel)
theorem n07872 : Solved ⟨10,0x60242112110c0a093807,0,0x0⟩ :=
  smaller 0x9658734210 0x6453120 9 (by decide +kernel)
theorem n07866 : Solved ⟨9,0x242112110c0a093807,1,0x1000101160000000000000000⟩ :=
  fork (s:=⟨9,0x242112110c0a093807,1,0x1000101160000000000000000⟩) (includeChild 65 n07867 (includeChild 66 n07868 (includeChild 68 n07869 (includeChild 72 n07870 (includeChild 80 n07871 (includeChild 96 n07872 (noneLeft _))))))) (by decide +kernel)
theorem n07873 : Solved ⟨9,0x412112110c0a093807,1,0x1000101140000000000000000⟩ :=
  overfull 0 (by decide +kernel)
theorem n07875 : Solved ⟨10,0x44422112110c0a093807,0,0x1000101000000000000000000⟩ :=
  identify 568 0xfedcba9875642310 0x6542031 (by decide +kernel)
theorem n07876 : Solved ⟨10,0x48422112110c0a093807,0,0x1000100000000000000000000⟩ :=
  overfull 3 (by decide +kernel)
theorem n07877 : Solved ⟨10,0x50422112110c0a093807,0,0x1000000000000000000000000⟩ :=
  identify 104 0xfebadc9847235601 0x6253041 (by decide +kernel)
theorem n07878 : Solved ⟨10,0x60422112110c0a093807,0,0x0⟩ :=
  identify 343 0xbafecd4985672301 0x2645301 (by decide +kernel)
theorem n07874 : Solved ⟨9,0x422112110c0a093807,1,0x1000101100000000000000000⟩ :=
  fork (s:=⟨9,0x422112110c0a093807,1,0x1000101100000000000000000⟩) (includeChild 68 n07875 (includeChild 72 n07876 (includeChild 80 n07877 (includeChild 96 n07878 (noneLeft _))))) (by decide +kernel)
theorem n07880 : Solved ⟨10,0x48442112110c0a093807,0,0x1000100000000000000000000⟩ :=
  overfull 3 (by decide +kernel)
theorem n07881 : Solved ⟨10,0x50442112110c0a093807,0,0x1000000000000000000000000⟩ :=
  smaller 0x8946375201 0x6210543 8 (by decide +kernel)
theorem n07882 : Solved ⟨10,0x60442112110c0a093807,0,0x0⟩ :=
  identify 598 0xfeacdb9863574201 0x6145230 (by decide +kernel)
theorem n07879 : Solved ⟨9,0x442112110c0a093807,1,0x1000101000000000000000000⟩ :=
  fork (s:=⟨9,0x442112110c0a093807,1,0x1000101000000000000000000⟩) (includeChild 72 n07880 (includeChild 80 n07881 (includeChild 96 n07882 (noneLeft _)))) (by decide +kernel)
theorem n07883 : Solved ⟨9,0x482112110c0a093807,1,0x1000100000000000000000000⟩ :=
  overfull 3 (by decide +kernel)
theorem n07884 : Solved ⟨9,0x502112110c0a093807,1,0x1000000000000000000000000⟩ :=
  smaller 0x846375201 0x6210543 8 (by decide +kernel)
theorem n07885 : Solved ⟨9,0x602112110c0a093807,1,0x0⟩ :=
  smaller 0x846375201 0x6210543 8 (by decide +kernel)
theorem n07864 : Solved ⟨8,0x2112110c0a093807,2,0x1000101160000001400000000⟩ :=
  fork (s:=⟨8,0x2112110c0a093807,2,0x1000101160000001400000000⟩) (includeChild 34 n07865 (includeChild 36 n07866 (includeChild 65 n07873 (includeChild 66 n07874 (includeChild 68 n07879 (includeChild 72 n07883 (includeChild 80 n07884 (includeChild 96 n07885 (noneLeft _))))))))) (by decide +kernel)
theorem n07886 : Solved ⟨8,0x2212110c0a093807,2,0x1000101160000001000000000⟩ :=
  smaller 0x75642310 0x6543201 7 (by decide +kernel)
theorem n07889 : Solved ⟨10,0x42412412110c0a093807,0,0x1000101100000000000000000⟩ :=
  identify 157 0xfedcab9874653210 0x6524310 (by decide +kernel)
theorem n07890 : Solved ⟨10,0x44412412110c0a093807,0,0x1000101000000000000000000⟩ :=
  identify 133 0xfedcab8976352410 0x6514302 (by decide +kernel)
theorem n07891 : Solved ⟨10,0x48412412110c0a093807,0,0x1000100000000000000000000⟩ :=
  overfull 3 (by decide +kernel)
theorem n07892 : Solved ⟨10,0x50412412110c0a093807,0,0x1000000000000000000000000⟩ :=
  identify 105 0xfedcab8973642510 0x6512304 (by decide +kernel)
theorem n07893 : Solved ⟨10,0x60412412110c0a093807,0,0x0⟩ :=
  identify 237 0xfecbad9865743210 0x6421530 (by decide +kernel)
theorem n07888 : Solved ⟨9,0x412412110c0a093807,1,0x1000101140000000000000000⟩ :=
  fork (s:=⟨9,0x412412110c0a093807,1,0x1000101140000000000000000⟩) (includeChild 66 n07889 (includeChild 68 n07890 (includeChild 72 n07891 (includeChild 80 n07892 (includeChild 96 n07893 (noneLeft _)))))) (by decide +kernel)
theorem n07894 : Solved ⟨9,0x422412110c0a093807,1,0x1000101100000000000000000⟩ :=
  smaller 0x875642310 0x6543201 8 (by decide +kernel)
theorem n07896 : Solved ⟨10,0x48442412110c0a093807,0,0x1000100000000000000000000⟩ :=
  overfull 3 (by decide +kernel)
theorem n07897 : Solved ⟨10,0x50442412110c0a093807,0,0x1000000000000000000000000⟩ :=
  identify 68 0xfedcba8973625410 0x6510324 (by decide +kernel)
theorem n07898 : Solved ⟨10,0x60442412110c0a093807,0,0x0⟩ :=
  identify 250 0xfecbad9865327410 0x6410532 (by decide +kernel)
theorem n07895 : Solved ⟨9,0x442412110c0a093807,1,0x1000101000000000000000000⟩ :=
  fork (s:=⟨9,0x442412110c0a093807,1,0x1000101000000000000000000⟩) (includeChild 72 n07896 (includeChild 80 n07897 (includeChild 96 n07898 (noneLeft _)))) (by decide +kernel)
theorem n07899 : Solved ⟨9,0x482412110c0a093807,1,0x1000100000000000000000000⟩ :=
  overfull 3 (by decide +kernel)
theorem n07901 : Solved ⟨10,0x60502412110c0a093807,0,0x0⟩ :=
  identify 259 0xfebacd9836257401 0x6102534 (by decide +kernel)
theorem n07900 : Solved ⟨9,0x502412110c0a093807,1,0x1000000000000000000000000⟩ :=
  fork (s:=⟨9,0x502412110c0a093807,1,0x1000000000000000000000000⟩) (includeChild 96 n07901 (noneLeft _)) (by decide +kernel)
theorem n07902 : Solved ⟨9,0x602412110c0a093807,1,0x0⟩ :=
  fork (s:=⟨9,0x602412110c0a093807,1,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n07887 : Solved ⟨8,0x2412110c0a093807,2,0x1000101160000000000000000⟩ :=
  fork (s:=⟨8,0x2412110c0a093807,2,0x1000101160000000000000000⟩) (includeChild 65 n07888 (includeChild 66 n07894 (includeChild 68 n07895 (includeChild 72 n07899 (includeChild 80 n07900 (includeChild 96 n07902 (noneLeft _))))))) (by decide +kernel)
theorem n07905 : Solved ⟨10,0x44424112110c0a093807,0,0x1000101000000000000000000⟩ :=
  identify 697 0xedcfab9874653210 0x5624103 (by decide +kernel)
theorem n07906 : Solved ⟨10,0x48424112110c0a093807,0,0x1000100000000000000000000⟩ :=
  overfull 3 (by decide +kernel)
theorem n07907 : Solved ⟨10,0x50424112110c0a093807,0,0x1000000000000000000000000⟩ :=
  identify 213 0xedcbaf4879635210 0x5261043 (by decide +kernel)
theorem n07908 : Solved ⟨10,0x60424112110c0a093807,0,0x0⟩ :=
  identify 391 0xbaedfc4987653201 0x2564310 (by decide +kernel)
theorem n07904 : Solved ⟨9,0x424112110c0a093807,1,0x1000101100000000000000000⟩ :=
  fork (s:=⟨9,0x424112110c0a093807,1,0x1000101100000000000000000⟩) (includeChild 68 n07905 (includeChild 72 n07906 (includeChild 80 n07907 (includeChild 96 n07908 (noneLeft _))))) (by decide +kernel)
theorem n07910 : Solved ⟨10,0x48444112110c0a093807,0,0x1000100000000000000000000⟩ :=
  overfull 3 (by decide +kernel)
theorem n07911 : Solved ⟨10,0x50444112110c0a093807,0,0x1000000000000000000000000⟩ :=
  identify 203 0xedcfab8793642510 0x5612034 (by decide +kernel)
theorem n07912 : Solved ⟨10,0x60444112110c0a093807,0,0x0⟩ :=
  identify 645 0xedabfc9638475210 0x5126403 (by decide +kernel)
theorem n07909 : Solved ⟨9,0x444112110c0a093807,1,0x1000101000000000000000000⟩ :=
  fork (s:=⟨9,0x444112110c0a093807,1,0x1000101000000000000000000⟩) (includeChild 72 n07910 (includeChild 80 n07911 (includeChild 96 n07912 (noneLeft _)))) (by decide +kernel)
theorem n07913 : Solved ⟨9,0x484112110c0a093807,1,0x1000100000000000000000000⟩ :=
  overfull 3 (by decide +kernel)
theorem n07915 : Solved ⟨10,0x60504112110c0a093807,0,0x0⟩ :=
  identify 594 0xedcbaf9463785210 0x5216043 (by decide +kernel)
theorem n07914 : Solved ⟨9,0x504112110c0a093807,1,0x1000000000000000000000000⟩ :=
  fork (s:=⟨9,0x504112110c0a093807,1,0x1000000000000000000000000⟩) (includeChild 96 n07915 (noneLeft _)) (by decide +kernel)
theorem n07916 : Solved ⟨9,0x604112110c0a093807,1,0x0⟩ :=
  fork (s:=⟨9,0x604112110c0a093807,1,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n07903 : Solved ⟨8,0x4112110c0a093807,2,0x1000101140000000000000000⟩ :=
  fork (s:=⟨8,0x4112110c0a093807,2,0x1000101140000000000000000⟩) (includeChild 66 n07904 (includeChild 68 n07909 (includeChild 72 n07913 (includeChild 80 n07914 (includeChild 96 n07916 (noneLeft _)))))) (by decide +kernel)
theorem n07917 : Solved ⟨8,0x4212110c0a093807,2,0x1000101100000000000000000⟩ :=
  smaller 0x75642310 0x6543201 7 (by decide +kernel)
theorem n07919 : Solved ⟨9,0x484412110c0a093807,1,0x1000100000000000000000000⟩ :=
  overfull 3 (by decide +kernel)
theorem n07921 : Solved ⟨10,0x60504412110c0a093807,0,0x0⟩ :=
  identify 406 0xedbacf9635274810 0x5102643 (by decide +kernel)
theorem n07920 : Solved ⟨9,0x504412110c0a093807,1,0x1000000000000000000000000⟩ :=
  fork (s:=⟨9,0x504412110c0a093807,1,0x1000000000000000000000000⟩) (includeChild 96 n07921 (noneLeft _)) (by decide +kernel)
theorem n07922 : Solved ⟨9,0x604412110c0a093807,1,0x0⟩ :=
  fork (s:=⟨9,0x604412110c0a093807,1,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n07918 : Solved ⟨8,0x4412110c0a093807,2,0x1000101000000000000000000⟩ :=
  fork (s:=⟨8,0x4412110c0a093807,2,0x1000101000000000000000000⟩) (includeChild 72 n07919 (includeChild 80 n07920 (includeChild 96 n07922 (noneLeft _)))) (by decide +kernel)
theorem n07923 : Solved ⟨8,0x4812110c0a093807,2,0x1000100000000000000000000⟩ :=
  overfull 3 (by decide +kernel)
theorem n07925 : Solved ⟨9,0x605012110c0a093807,1,0x0⟩ :=
  fork (s:=⟨9,0x605012110c0a093807,1,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n07924 : Solved ⟨8,0x5012110c0a093807,2,0x1000000000000000000000000⟩ :=
  fork (s:=⟨8,0x5012110c0a093807,2,0x1000000000000000000000000⟩) (includeChild 96 n07925 (noneLeft _)) (by decide +kernel)
theorem n07926 : Solved ⟨8,0x6012110c0a093807,2,0x0⟩ :=
  fork (s:=⟨8,0x6012110c0a093807,2,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n07840 : Solved ⟨7,0x12110c0a093807,3,0x1000101160000001600100000⟩ :=
  fork (s:=⟨7,0x12110c0a093807,3,0x1000101160000001600100000⟩) (includeChild 20 n07841 (includeChild 33 n07864 (includeChild 34 n07886 (includeChild 36 n07887 (includeChild 65 n07903 (includeChild 66 n07917 (includeChild 68 n07918 (includeChild 72 n07923 (includeChild 80 n07924 (includeChild 96 n07926 (noneLeft _))))))))))) (by decide +kernel)
theorem n07927 : Solved ⟨7,0x14110c0a093807,3,0x1000101160000001600000000⟩ :=
  smaller 0x6534210 0x6543120 6 (by decide +kernel)
theorem n07929 : Solved ⟨8,0x2221110c0a093807,2,0x1000101160000001000000000⟩ :=
  smaller 0x57643210 0x6453210 6 (by decide +kernel)
theorem n07930 : Solved ⟨8,0x2421110c0a093807,2,0x1000101160000000000000000⟩ :=
  smaller 0x57643210 0x6453210 6 (by decide +kernel)
theorem n07931 : Solved ⟨8,0x4121110c0a093807,2,0x1000101140000000000000000⟩ :=
  overfull 0 (by decide +kernel)
theorem n07934 : Solved ⟨10,0x48444221110c0a093807,0,0x1000100000000000000000000⟩ :=
  overfull 3 (by decide +kernel)
theorem n07935 : Solved ⟨10,0x50444221110c0a093807,0,0x1000000000000000000000000⟩ :=
  identify 477 0xedfbac6879435210 0x5621403 (by decide +kernel)
theorem n07936 : Solved ⟨10,0x60444221110c0a093807,0,0x0⟩ :=
  smaller 0x9875643210 0x6453210 9 (by decide +kernel)
theorem n07933 : Solved ⟨9,0x444221110c0a093807,1,0x1000101000000000000000000⟩ :=
  fork (s:=⟨9,0x444221110c0a093807,1,0x1000101000000000000000000⟩) (includeChild 72 n07934 (includeChild 80 n07935 (includeChild 96 n07936 (noneLeft _)))) (by decide +kernel)
theorem n07937 : Solved ⟨9,0x484221110c0a093807,1,0x1000100000000000000000000⟩ :=
  overfull 3 (by decide +kernel)
theorem n07939 : Solved ⟨10,0x60504221110c0a093807,0,0x0⟩ :=
  smaller 0x7984365201 0x6210543 8 (by decide +kernel)
theorem n07938 : Solved ⟨9,0x504221110c0a093807,1,0x1000000000000000000000000⟩ :=
  fork (s:=⟨9,0x504221110c0a093807,1,0x1000000000000000000000000⟩) (includeChild 96 n07939 (noneLeft _)) (by decide +kernel)
theorem n07940 : Solved ⟨9,0x604221110c0a093807,1,0x0⟩ :=
  smaller 0x875643210 0x6453210 8 (by decide +kernel)
theorem n07932 : Solved ⟨8,0x4221110c0a093807,2,0x1000101100000000000000000⟩ :=
  fork (s:=⟨8,0x4221110c0a093807,2,0x1000101100000000000000000⟩) (includeChild 68 n07933 (includeChild 72 n07937 (includeChild 80 n07938 (includeChild 96 n07940 (noneLeft _))))) (by decide +kernel)
theorem n07941 : Solved ⟨8,0x4421110c0a093807,2,0x1000101000000000000000000⟩ :=
  smaller 0x76534210 0x6543120 7 (by decide +kernel)
theorem n07942 : Solved ⟨8,0x4821110c0a093807,2,0x1000100000000000000000000⟩ :=
  overfull 3 (by decide +kernel)
theorem n07943 : Solved ⟨8,0x5021110c0a093807,2,0x1000000000000000000000000⟩ :=
  smaller 0x74365201 0x6210543 7 (by decide +kernel)
theorem n07944 : Solved ⟨8,0x6021110c0a093807,2,0x0⟩ :=
  smaller 0x75643210 0x6453210 7 (by decide +kernel)
theorem n07928 : Solved ⟨7,0x21110c0a093807,3,0x1000101160000001400000000⟩ :=
  fork (s:=⟨7,0x21110c0a093807,3,0x1000101160000001400000000⟩) (includeChild 34 n07929 (includeChild 36 n07930 (includeChild 65 n07931 (includeChild 66 n07932 (includeChild 68 n07941 (includeChild 72 n07942 (includeChild 80 n07943 (includeChild 96 n07944 (noneLeft _))))))))) (by decide +kernel)
theorem n07946 : Solved ⟨8,0x2422110c0a093807,2,0x1000101160000000000000000⟩ :=
  smaller 0x57642310 0x6453201 6 (by decide +kernel)
theorem n07949 : Solved ⟨10,0x44424122110c0a093807,0,0x1000101000000000000000000⟩ :=
  identify 986 0xcbedfa5698743210 0x4562103 (by decide +kernel)
theorem n07950 : Solved ⟨10,0x48424122110c0a093807,0,0x1000100000000000000000000⟩ :=
  overfull 3 (by decide +kernel)
theorem n07951 : Solved ⟨10,0x50424122110c0a093807,0,0x1000000000000000000000000⟩ :=
  identify 373 0xbaedfc4697852301 0x2564301 (by decide +kernel)
theorem n07952 : Solved ⟨10,0x60424122110c0a093807,0,0x0⟩ :=
  smaller 0x9785642310 0x6453201 9 (by decide +kernel)
theorem n07948 : Solved ⟨9,0x424122110c0a093807,1,0x1000101100000000000000000⟩ :=
  fork (s:=⟨9,0x424122110c0a093807,1,0x1000101100000000000000000⟩) (includeChild 68 n07949 (includeChild 72 n07950 (includeChild 80 n07951 (includeChild 96 n07952 (noneLeft _))))) (by decide +kernel)
theorem n07954 : Solved ⟨10,0x48444122110c0a093807,0,0x1000100000000000000000000⟩ :=
  overfull 3 (by decide +kernel)
theorem n07955 : Solved ⟨10,0x50444122110c0a093807,0,0x1000000000000000000000000⟩ :=
  identify 640 0xedfbac6897435210 0x5621403 (by decide +kernel)
theorem n07956 : Solved ⟨10,0x60444122110c0a093807,0,0x0⟩ :=
  identify 446 0xdcfabe5897634210 0x4612503 (by decide +kernel)
theorem n07953 : Solved ⟨9,0x444122110c0a093807,1,0x1000101000000000000000000⟩ :=
  fork (s:=⟨9,0x444122110c0a093807,1,0x1000101000000000000000000⟩) (includeChild 72 n07954 (includeChild 80 n07955 (includeChild 96 n07956 (noneLeft _)))) (by decide +kernel)
theorem n07957 : Solved ⟨9,0x484122110c0a093807,1,0x1000100000000000000000000⟩ :=
  overfull 3 (by decide +kernel)
theorem n07959 : Solved ⟨10,0x60504122110c0a093807,0,0x0⟩ :=
  identify 474 0xcbfdea4897563201 0x2645130 (by decide +kernel)
theorem n07958 : Solved ⟨9,0x504122110c0a093807,1,0x1000000000000000000000000⟩ :=
  fork (s:=⟨9,0x504122110c0a093807,1,0x1000000000000000000000000⟩) (includeChild 96 n07959 (noneLeft _)) (by decide +kernel)
theorem n07960 : Solved ⟨9,0x604122110c0a093807,1,0x0⟩ :=
  fork (s:=⟨9,0x604122110c0a093807,1,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n07947 : Solved ⟨8,0x4122110c0a093807,2,0x1000101140000000000000000⟩ :=
  fork (s:=⟨8,0x4122110c0a093807,2,0x1000101140000000000000000⟩) (includeChild 66 n07948 (includeChild 68 n07953 (includeChild 72 n07957 (includeChild 80 n07958 (includeChild 96 n07960 (noneLeft _)))))) (by decide +kernel)
theorem n07961 : Solved ⟨8,0x4222110c0a093807,2,0x1000101100000000000000000⟩ :=
  smaller 0x75642310 0x6453201 7 (by decide +kernel)
theorem n07963 : Solved ⟨9,0x484422110c0a093807,1,0x1000100000000000000000000⟩ :=
  overfull 3 (by decide +kernel)
theorem n07965 : Solved ⟨10,0x60504422110c0a093807,0,0x0⟩ :=
  identify 610 0xfbadec8976352401 0x6104523 (by decide +kernel)
theorem n07964 : Solved ⟨9,0x504422110c0a093807,1,0x1000000000000000000000000⟩ :=
  fork (s:=⟨9,0x504422110c0a093807,1,0x1000000000000000000000000⟩) (includeChild 96 n07965 (noneLeft _)) (by decide +kernel)
theorem n07966 : Solved ⟨9,0x604422110c0a093807,1,0x0⟩ :=
  smaller 0x875642310 0x6453201 8 (by decide +kernel)
theorem n07962 : Solved ⟨8,0x4422110c0a093807,2,0x1000101000000000000000000⟩ :=
  fork (s:=⟨8,0x4422110c0a093807,2,0x1000101000000000000000000⟩) (includeChild 72 n07963 (includeChild 80 n07964 (includeChild 96 n07966 (noneLeft _)))) (by decide +kernel)
theorem n07967 : Solved ⟨8,0x4822110c0a093807,2,0x1000100000000000000000000⟩ :=
  overfull 3 (by decide +kernel)
theorem n07969 : Solved ⟨9,0x605022110c0a093807,1,0x0⟩ :=
  fork (s:=⟨9,0x605022110c0a093807,1,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n07968 : Solved ⟨8,0x5022110c0a093807,2,0x1000000000000000000000000⟩ :=
  fork (s:=⟨8,0x5022110c0a093807,2,0x1000000000000000000000000⟩) (includeChild 96 n07969 (noneLeft _)) (by decide +kernel)
theorem n07970 : Solved ⟨8,0x6022110c0a093807,2,0x0⟩ :=
  smaller 0x75642310 0x6453201 7 (by decide +kernel)
theorem n07945 : Solved ⟨7,0x22110c0a093807,3,0x1000101160000001000000000⟩ :=
  fork (s:=⟨7,0x22110c0a093807,3,0x1000101160000001000000000⟩) (includeChild 36 n07946 (includeChild 65 n07947 (includeChild 66 n07961 (includeChild 68 n07962 (includeChild 72 n07967 (includeChild 80 n07968 (includeChild 96 n07970 (noneLeft _)))))))) (by decide +kernel)
theorem n07971 : Solved ⟨7,0x24110c0a093807,3,0x1000101160000000000000000⟩ :=
  smaller 0x6534210 0x6543120 6 (by decide +kernel)
theorem n07975 : Solved ⟨10,0x48444241110c0a093807,0,0x1000100000000000000000000⟩ :=
  overfull 3 (by decide +kernel)
theorem n07976 : Solved ⟨10,0x50444241110c0a093807,0,0x1000000000000000000000000⟩ :=
  identify 705 0xfedbac8473956210 0x5214603 (by decide +kernel)
theorem n07977 : Solved ⟨10,0x60444241110c0a093807,0,0x0⟩ :=
  identify 989 0xdcfeba5984736210 0x4521603 (by decide +kernel)
theorem n07974 : Solved ⟨9,0x444241110c0a093807,1,0x1000101000000000000000000⟩ :=
  fork (s:=⟨9,0x444241110c0a093807,1,0x1000101000000000000000000⟩) (includeChild 72 n07975 (includeChild 80 n07976 (includeChild 96 n07977 (noneLeft _)))) (by decide +kernel)
theorem n07978 : Solved ⟨9,0x484241110c0a093807,1,0x1000100000000000000000000⟩ :=
  overfull 3 (by decide +kernel)
theorem n07980 : Solved ⟨10,0x60504241110c0a093807,0,0x0⟩ :=
  identify 740 0xcbfeda4985736201 0x2541630 (by decide +kernel)
theorem n07979 : Solved ⟨9,0x504241110c0a093807,1,0x1000000000000000000000000⟩ :=
  fork (s:=⟨9,0x504241110c0a093807,1,0x1000000000000000000000000⟩) (includeChild 96 n07980 (noneLeft _)) (by decide +kernel)
theorem n07981 : Solved ⟨9,0x604241110c0a093807,1,0x0⟩ :=
  fork (s:=⟨9,0x604241110c0a093807,1,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n07973 : Solved ⟨8,0x4241110c0a093807,2,0x1000101100000000000000000⟩ :=
  fork (s:=⟨8,0x4241110c0a093807,2,0x1000101100000000000000000⟩) (includeChild 68 n07974 (includeChild 72 n07978 (includeChild 80 n07979 (includeChild 96 n07981 (noneLeft _))))) (by decide +kernel)
theorem n07982 : Solved ⟨8,0x4441110c0a093807,2,0x1000101000000000000000000⟩ :=
  smaller 0x76534210 0x6543120 7 (by decide +kernel)
theorem n07983 : Solved ⟨8,0x4841110c0a093807,2,0x1000100000000000000000000⟩ :=
  overfull 3 (by decide +kernel)
theorem n07985 : Solved ⟨9,0x605041110c0a093807,1,0x0⟩ :=
  fork (s:=⟨9,0x605041110c0a093807,1,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n07984 : Solved ⟨8,0x5041110c0a093807,2,0x1000000000000000000000000⟩ :=
  fork (s:=⟨8,0x5041110c0a093807,2,0x1000000000000000000000000⟩) (includeChild 96 n07985 (noneLeft _)) (by decide +kernel)
theorem n07986 : Solved ⟨8,0x6041110c0a093807,2,0x0⟩ :=
  fork (s:=⟨8,0x6041110c0a093807,2,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n07972 : Solved ⟨7,0x41110c0a093807,3,0x1000101140000000000000000⟩ :=
  fork (s:=⟨7,0x41110c0a093807,3,0x1000101140000000000000000⟩) (includeChild 66 n07973 (includeChild 68 n07982 (includeChild 72 n07983 (includeChild 80 n07984 (includeChild 96 n07986 (noneLeft _)))))) (by decide +kernel)
theorem n07989 : Solved ⟨9,0x484442110c0a093807,1,0x1000100000000000000000000⟩ :=
  overfull 3 (by decide +kernel)
theorem n07991 : Solved ⟨10,0x60504442110c0a093807,0,0x0⟩ :=
  identify 498 0xfecbad9746352810 0x5210463 (by decide +kernel)
theorem n07990 : Solved ⟨9,0x504442110c0a093807,1,0x1000000000000000000000000⟩ :=
  fork (s:=⟨9,0x504442110c0a093807,1,0x1000000000000000000000000⟩) (includeChild 96 n07991 (noneLeft _)) (by decide +kernel)
theorem n07992 : Solved ⟨9,0x604442110c0a093807,1,0x0⟩ :=
  fork (s:=⟨9,0x604442110c0a093807,1,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n07988 : Solved ⟨8,0x4442110c0a093807,2,0x1000101000000000000000000⟩ :=
  fork (s:=⟨8,0x4442110c0a093807,2,0x1000101000000000000000000⟩) (includeChild 72 n07989 (includeChild 80 n07990 (includeChild 96 n07992 (noneLeft _)))) (by decide +kernel)
theorem n07993 : Solved ⟨8,0x4842110c0a093807,2,0x1000100000000000000000000⟩ :=
  overfull 3 (by decide +kernel)
theorem n07995 : Solved ⟨9,0x605042110c0a093807,1,0x0⟩ :=
  fork (s:=⟨9,0x605042110c0a093807,1,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n07994 : Solved ⟨8,0x5042110c0a093807,2,0x1000000000000000000000000⟩ :=
  fork (s:=⟨8,0x5042110c0a093807,2,0x1000000000000000000000000⟩) (includeChild 96 n07995 (noneLeft _)) (by decide +kernel)
theorem n07996 : Solved ⟨8,0x6042110c0a093807,2,0x0⟩ :=
  fork (s:=⟨8,0x6042110c0a093807,2,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n07987 : Solved ⟨7,0x42110c0a093807,3,0x1000101100000000000000000⟩ :=
  fork (s:=⟨7,0x42110c0a093807,3,0x1000101100000000000000000⟩) (includeChild 68 n07988 (includeChild 72 n07993 (includeChild 80 n07994 (includeChild 96 n07996 (noneLeft _))))) (by decide +kernel)
theorem n07997 : Solved ⟨7,0x44110c0a093807,3,0x1000101000000000000000000⟩ :=
  smaller 0x6534210 0x6543120 6 (by decide +kernel)
theorem n07998 : Solved ⟨7,0x48110c0a093807,3,0x1000100000000000000000000⟩ :=
  overfull 3 (by decide +kernel)
theorem n08000 : Solved ⟨8,0x6050110c0a093807,2,0x0⟩ :=
  fork (s:=⟨8,0x6050110c0a093807,2,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n07999 : Solved ⟨7,0x50110c0a093807,3,0x1000000000000000000000000⟩ :=
  fork (s:=⟨7,0x50110c0a093807,3,0x1000000000000000000000000⟩) (includeChild 96 n08000 (noneLeft _)) (by decide +kernel)
theorem n08001 : Solved ⟨7,0x60110c0a093807,3,0x0⟩ :=
  fork (s:=⟨7,0x60110c0a093807,3,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n07839 : Solved ⟨6,0x110c0a093807,4,0x1000101160000001600140000⟩ :=
  fork (s:=⟨6,0x110c0a093807,4,0x1000101160000001600140000⟩) (includeChild 18 n07840 (includeChild 20 n07927 (includeChild 33 n07928 (includeChild 34 n07945 (includeChild 36 n07971 (includeChild 65 n07972 (includeChild 66 n07987 (includeChild 68 n07997 (includeChild 72 n07998 (includeChild 80 n07999 (includeChild 96 n08001 (noneLeft _)))))))))))) (by decide +kernel)
theorem n08002 : Solved ⟨6,0x120c0a093807,4,0x1000101160000001600100000⟩ :=
  smaller 0x542310 0x6543201 5 (by decide +kernel)
theorem n08003 : Solved ⟨6,0x140c0a093807,4,0x1000101160000001600000000⟩ :=
  smaller 0x534210 0x6543120 5 (by decide +kernel)
theorem n08004 : Solved ⟨6,0x210c0a093807,4,0x1000101160000001400000000⟩ :=
  smaller 0x543210 0x6453210 5 (by decide +kernel)
theorem n08005 : Solved ⟨6,0x220c0a093807,4,0x1000101160000001000000000⟩ :=
  smaller 0x543210 0x6453210 5 (by decide +kernel)
theorem n08006 : Solved ⟨6,0x240c0a093807,4,0x1000101160000000000000000⟩ :=
  smaller 0x543210 0x6453210 5 (by decide +kernel)
theorem n08010 : Solved ⟨9,0x484442410c0a093807,1,0x1000100000000000000000000⟩ :=
  overfull 3 (by decide +kernel)
theorem n08012 : Solved ⟨10,0x60504442410c0a093807,0,0x0⟩ :=
  overfull 6 (by decide +kernel)
theorem n08011 : Solved ⟨9,0x504442410c0a093807,1,0x1000000000000000000000000⟩ :=
  fork (s:=⟨9,0x504442410c0a093807,1,0x1000000000000000000000000⟩) (includeChild 96 n08012 (noneLeft _)) (by decide +kernel)
theorem n08013 : Solved ⟨9,0x604442410c0a093807,1,0x0⟩ :=
  smaller 0x876543210 0x6453210 8 (by decide +kernel)
theorem n08009 : Solved ⟨8,0x4442410c0a093807,2,0x1000101000000000000000000⟩ :=
  fork (s:=⟨8,0x4442410c0a093807,2,0x1000101000000000000000000⟩) (includeChild 72 n08010 (includeChild 80 n08011 (includeChild 96 n08013 (noneLeft _)))) (by decide +kernel)
theorem n08014 : Solved ⟨8,0x4842410c0a093807,2,0x1000100000000000000000000⟩ :=
  overfull 3 (by decide +kernel)
theorem n08016 : Solved ⟨9,0x605042410c0a093807,1,0x0⟩ :=
  fork (s:=⟨9,0x605042410c0a093807,1,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n08015 : Solved ⟨8,0x5042410c0a093807,2,0x1000000000000000000000000⟩ :=
  fork (s:=⟨8,0x5042410c0a093807,2,0x1000000000000000000000000⟩) (includeChild 96 n08016 (noneLeft _)) (by decide +kernel)
theorem n08017 : Solved ⟨8,0x6042410c0a093807,2,0x0⟩ :=
  smaller 0x76543210 0x6453210 7 (by decide +kernel)
theorem n08008 : Solved ⟨7,0x42410c0a093807,3,0x1000101100000000000000000⟩ :=
  fork (s:=⟨7,0x42410c0a093807,3,0x1000101100000000000000000⟩) (includeChild 68 n08009 (includeChild 72 n08014 (includeChild 80 n08015 (includeChild 96 n08017 (noneLeft _))))) (by decide +kernel)
theorem n08018 : Solved ⟨7,0x44410c0a093807,3,0x1000101000000000000000000⟩ :=
  smaller 0x6534210 0x6543120 6 (by decide +kernel)
theorem n08019 : Solved ⟨7,0x48410c0a093807,3,0x1000100000000000000000000⟩ :=
  overfull 3 (by decide +kernel)
theorem n08021 : Solved ⟨8,0x6050410c0a093807,2,0x0⟩ :=
  fork (s:=⟨8,0x6050410c0a093807,2,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n08020 : Solved ⟨7,0x50410c0a093807,3,0x1000000000000000000000000⟩ :=
  fork (s:=⟨7,0x50410c0a093807,3,0x1000000000000000000000000⟩) (includeChild 96 n08021 (noneLeft _)) (by decide +kernel)
theorem n08022 : Solved ⟨7,0x60410c0a093807,3,0x0⟩ :=
  smaller 0x6543210 0x6453210 6 (by decide +kernel)
theorem n08007 : Solved ⟨6,0x410c0a093807,4,0x1000101140000000000000000⟩ :=
  fork (s:=⟨6,0x410c0a093807,4,0x1000101140000000000000000⟩) (includeChild 66 n08008 (includeChild 68 n08018 (includeChild 72 n08019 (includeChild 80 n08020 (includeChild 96 n08022 (noneLeft _)))))) (by decide +kernel)
theorem n08023 : Solved ⟨6,0x420c0a093807,4,0x1000101100000000000000000⟩ :=
  smaller 0x542310 0x6543201 5 (by decide +kernel)
theorem n08024 : Solved ⟨6,0x440c0a093807,4,0x1000101000000000000000000⟩ :=
  smaller 0x534210 0x6543120 5 (by decide +kernel)
theorem n08025 : Solved ⟨6,0x480c0a093807,4,0x1000100000000000000000000⟩ :=
  overfull 3 (by decide +kernel)
theorem n08027 : Solved ⟨7,0x60500c0a093807,3,0x0⟩ :=
  fork (s:=⟨7,0x60500c0a093807,3,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n08026 : Solved ⟨6,0x500c0a093807,4,0x1000000000000000000000000⟩ :=
  fork (s:=⟨6,0x500c0a093807,4,0x1000000000000000000000000⟩) (includeChild 96 n08027 (noneLeft _)) (by decide +kernel)
theorem n08028 : Solved ⟨6,0x600c0a093807,4,0x0⟩ :=
  smaller 0x543210 0x6453210 5 (by decide +kernel)
theorem n07838 : Solved ⟨5,0xc0a093807,5,0x1000101160000001600160000⟩ :=
  fork (s:=⟨5,0xc0a093807,5,0x1000101160000001600160000⟩) (includeChild 17 n07839 (includeChild 18 n08002 (includeChild 20 n08003 (includeChild 33 n08004 (includeChild 34 n08005 (includeChild 36 n08006 (includeChild 65 n08007 (includeChild 66 n08023 (includeChild 68 n08024 (includeChild 72 n08025 (includeChild 80 n08026 (includeChild 96 n08028 (noneLeft _))))))))))))) (by decide +kernel)
end Prism.Frontier
end

section
set_option genInjectivity false
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 16384
namespace Prism.Frontier
theorem n08031 : Solved ⟨7,0x1412110a093807,3,0x1000101160000001600000000⟩ :=
  smaller 0x3265410 0x6534210 4 (by decide +kernel)
theorem n08032 : Solved ⟨7,0x2112110a093807,3,0x1000101160000001400000000⟩ :=
  smaller 0x5364201 0x6210543 4 (by decide +kernel)
theorem n08033 : Solved ⟨7,0x2212110a093807,3,0x1000101160000001000000000⟩ :=
  smaller 0x6452310 0x6543201 6 (by decide +kernel)
theorem n08037 : Solved ⟨10,0x4442412412110a093807,0,0x1000101000000000000000000⟩ :=
  identify 877 0xedfabc6987325410 0x5623410 (by decide +kernel)
theorem n08038 : Solved ⟨10,0x4842412412110a093807,0,0x1000100000000000000000000⟩ :=
  identify 959 0xbaedfc6987543201 0x2564310 (by decide +kernel)
theorem n08039 : Solved ⟨10,0x5042412412110a093807,0,0x1000000000000000000000000⟩ :=
  smaller 0x9876325410 0x6534210 9 (by decide +kernel)
theorem n08040 : Solved ⟨10,0x6042412412110a093807,0,0x0⟩ :=
  identify 334 0xbafdce6987543201 0x2643510 (by decide +kernel)
theorem n08036 : Solved ⟨9,0x42412412110a093807,1,0x1000101100000000000000000⟩ :=
  fork (s:=⟨9,0x42412412110a093807,1,0x1000101100000000000000000⟩) (includeChild 68 n08037 (includeChild 72 n08038 (includeChild 80 n08039 (includeChild 96 n08040 (noneLeft _))))) (by decide +kernel)
theorem n08042 : Solved ⟨10,0x4844412412110a093807,0,0x1000100000000000000000000⟩ :=
  identify 625 0xedfabc6879534210 0x5612403 (by decide +kernel)
theorem n08043 : Solved ⟨10,0x5044412412110a093807,0,0x1000000000000000000000000⟩ :=
  smaller 0x9876325410 0x6534210 9 (by decide +kernel)
theorem n08044 : Solved ⟨10,0x6044412412110a093807,0,0x0⟩ :=
  identify 317 0xfadceb9875342601 0x6143520 (by decide +kernel)
theorem n08041 : Solved ⟨9,0x44412412110a093807,1,0x1000101000000000000000000⟩ :=
  fork (s:=⟨9,0x44412412110a093807,1,0x1000101000000000000000000⟩) (includeChild 72 n08042 (includeChild 80 n08043 (includeChild 96 n08044 (noneLeft _)))) (by decide +kernel)
theorem n08046 : Solved ⟨10,0x5048412412110a093807,0,0x1000000000000000000000000⟩ :=
  smaller 0x7986534201 0x6210543 8 (by decide +kernel)
theorem n08047 : Solved ⟨10,0x6048412412110a093807,0,0x0⟩ :=
  smaller 0x7986534201 0x6210543 8 (by decide +kernel)
theorem n08045 : Solved ⟨9,0x48412412110a093807,1,0x1000100000000000000000000⟩ :=
  fork (s:=⟨9,0x48412412110a093807,1,0x1000100000000000000000000⟩) (includeChild 80 n08046 (includeChild 96 n08047 (noneLeft _))) (by decide +kernel)
theorem n08048 : Solved ⟨9,0x50412412110a093807,1,0x1000000000000000000000000⟩ :=
  smaller 0x876325410 0x6534210 8 (by decide +kernel)
theorem n08049 : Solved ⟨9,0x60412412110a093807,1,0x0⟩ :=
  fork (s:=⟨9,0x60412412110a093807,1,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n08035 : Solved ⟨8,0x412412110a093807,2,0x1000101140000000000000000⟩ :=
  fork (s:=⟨8,0x412412110a093807,2,0x1000101140000000000000000⟩) (includeChild 66 n08036 (includeChild 68 n08041 (includeChild 72 n08045 (includeChild 80 n08048 (includeChild 96 n08049 (noneLeft _)))))) (by decide +kernel)
theorem n08050 : Solved ⟨8,0x422412110a093807,2,0x1000101100000000000000000⟩ :=
  smaller 0x76452310 0x6543201 7 (by decide +kernel)
theorem n08052 : Solved ⟨9,0x48442412110a093807,1,0x1000100000000000000000000⟩ :=
  smaller 0x786534201 0x6210543 7 (by decide +kernel)
theorem n08053 : Solved ⟨9,0x50442412110a093807,1,0x1000000000000000000000000⟩ :=
  smaller 0x876325410 0x6534210 8 (by decide +kernel)
theorem n08054 : Solved ⟨9,0x60442412110a093807,1,0x0⟩ :=
  fork (s:=⟨9,0x60442412110a093807,1,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n08051 : Solved ⟨8,0x442412110a093807,2,0x1000101000000000000000000⟩ :=
  fork (s:=⟨8,0x442412110a093807,2,0x1000101000000000000000000⟩) (includeChild 72 n08052 (includeChild 80 n08053 (includeChild 96 n08054 (noneLeft _)))) (by decide +kernel)
theorem n08055 : Solved ⟨8,0x482412110a093807,2,0x1000100000000000000000000⟩ :=
  smaller 0x76534201 0x6210543 7 (by decide +kernel)
theorem n08056 : Solved ⟨8,0x502412110a093807,2,0x1000000000000000000000000⟩ :=
  smaller 0x76325410 0x6534210 7 (by decide +kernel)
theorem n08057 : Solved ⟨8,0x602412110a093807,2,0x0⟩ :=
  smaller 0x76534201 0x6210543 7 (by decide +kernel)
theorem n08034 : Solved ⟨7,0x2412110a093807,3,0x1000101160000000000000000⟩ :=
  fork (s:=⟨7,0x2412110a093807,3,0x1000101160000000000000000⟩) (includeChild 65 n08035 (includeChild 66 n08050 (includeChild 68 n08051 (includeChild 72 n08055 (includeChild 80 n08056 (includeChild 96 n08057 (noneLeft _))))))) (by decide +kernel)
theorem n08061 : Solved ⟨10,0x4844424112110a093807,0,0x1000100000000000000000000⟩ :=
  identify 893 0xfedbac8547693210 0x5246103 (by decide +kernel)
theorem n08062 : Solved ⟨10,0x5044424112110a093807,0,0x1000000000000000000000000⟩ :=
  smaller 0x9876325410 0x6534210 9 (by decide +kernel)
theorem n08063 : Solved ⟨10,0x6044424112110a093807,0,0x0⟩ :=
  identify 409 0xbafedc8954327601 0x2543610 (by decide +kernel)
theorem n08060 : Solved ⟨9,0x44424112110a093807,1,0x1000101000000000000000000⟩ :=
  fork (s:=⟨9,0x44424112110a093807,1,0x1000101000000000000000000⟩) (includeChild 72 n08061 (includeChild 80 n08062 (includeChild 96 n08063 (noneLeft _)))) (by decide +kernel)
theorem n08065 : Solved ⟨10,0x5048424112110a093807,0,0x1000000000000000000000000⟩ :=
  identify 212 0xcbafed8976325401 0x2563410 (by decide +kernel)
theorem n08066 : Solved ⟨10,0x6048424112110a093807,0,0x0⟩ :=
  identify 224 0xcbafed9548763201 0x2546310 (by decide +kernel)
theorem n08064 : Solved ⟨9,0x48424112110a093807,1,0x1000100000000000000000000⟩ :=
  fork (s:=⟨9,0x48424112110a093807,1,0x1000100000000000000000000⟩) (includeChild 80 n08065 (includeChild 96 n08066 (noneLeft _))) (by decide +kernel)
theorem n08067 : Solved ⟨9,0x50424112110a093807,1,0x1000000000000000000000000⟩ :=
  smaller 0x876325410 0x6534210 8 (by decide +kernel)
theorem n08068 : Solved ⟨9,0x60424112110a093807,1,0x0⟩ :=
  fork (s:=⟨9,0x60424112110a093807,1,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n08059 : Solved ⟨8,0x424112110a093807,2,0x1000101100000000000000000⟩ :=
  fork (s:=⟨8,0x424112110a093807,2,0x1000101100000000000000000⟩) (includeChild 68 n08060 (includeChild 72 n08064 (includeChild 80 n08067 (includeChild 96 n08068 (noneLeft _))))) (by decide +kernel)
theorem n08071 : Solved ⟨10,0x5048444112110a093807,0,0x1000000000000000000000000⟩ :=
  smaller 0x7698534201 0x6210543 7 (by decide +kernel)
theorem n08072 : Solved ⟨10,0x6048444112110a093807,0,0x0⟩ :=
  identify 745 0xcbfeda7954382601 0x2541360 (by decide +kernel)
theorem n08070 : Solved ⟨9,0x48444112110a093807,1,0x1000100000000000000000000⟩ :=
  fork (s:=⟨9,0x48444112110a093807,1,0x1000100000000000000000000⟩) (includeChild 80 n08071 (includeChild 96 n08072 (noneLeft _))) (by decide +kernel)
theorem n08073 : Solved ⟨9,0x50444112110a093807,1,0x1000000000000000000000000⟩ :=
  smaller 0x876325410 0x6534210 8 (by decide +kernel)
theorem n08074 : Solved ⟨9,0x60444112110a093807,1,0x0⟩ :=
  fork (s:=⟨9,0x60444112110a093807,1,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n08069 : Solved ⟨8,0x444112110a093807,2,0x1000101000000000000000000⟩ :=
  fork (s:=⟨8,0x444112110a093807,2,0x1000101000000000000000000⟩) (includeChild 72 n08070 (includeChild 80 n08073 (includeChild 96 n08074 (noneLeft _)))) (by decide +kernel)
theorem n08076 : Solved ⟨9,0x50484112110a093807,1,0x1000000000000000000000000⟩ :=
  smaller 0x687534201 0x6210543 7 (by decide +kernel)
theorem n08077 : Solved ⟨9,0x60484112110a093807,1,0x0⟩ :=
  smaller 0x687534201 0x6210543 7 (by decide +kernel)
theorem n08075 : Solved ⟨8,0x484112110a093807,2,0x1000100000000000000000000⟩ :=
  fork (s:=⟨8,0x484112110a093807,2,0x1000100000000000000000000⟩) (includeChild 80 n08076 (includeChild 96 n08077 (noneLeft _))) (by decide +kernel)
theorem n08078 : Solved ⟨8,0x504112110a093807,2,0x1000000000000000000000000⟩ :=
  smaller 0x76325410 0x6534210 7 (by decide +kernel)
theorem n08079 : Solved ⟨8,0x604112110a093807,2,0x0⟩ :=
  fork (s:=⟨8,0x604112110a093807,2,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n08058 : Solved ⟨7,0x4112110a093807,3,0x1000101140000000000000000⟩ :=
  fork (s:=⟨7,0x4112110a093807,3,0x1000101140000000000000000⟩) (includeChild 66 n08059 (includeChild 68 n08069 (includeChild 72 n08075 (includeChild 80 n08078 (includeChild 96 n08079 (noneLeft _)))))) (by decide +kernel)
theorem n08080 : Solved ⟨7,0x4212110a093807,3,0x1000101100000000000000000⟩ :=
  smaller 0x6452310 0x6543201 6 (by decide +kernel)
theorem n08082 : Solved ⟨8,0x484412110a093807,2,0x1000100000000000000000000⟩ :=
  smaller 0x67534201 0x6210543 6 (by decide +kernel)
theorem n08083 : Solved ⟨8,0x504412110a093807,2,0x1000000000000000000000000⟩ :=
  smaller 0x76325410 0x6534210 7 (by decide +kernel)
theorem n08084 : Solved ⟨8,0x604412110a093807,2,0x0⟩ :=
  fork (s:=⟨8,0x604412110a093807,2,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n08081 : Solved ⟨7,0x4412110a093807,3,0x1000101000000000000000000⟩ :=
  fork (s:=⟨7,0x4412110a093807,3,0x1000101000000000000000000⟩) (includeChild 72 n08082 (includeChild 80 n08083 (includeChild 96 n08084 (noneLeft _)))) (by decide +kernel)
theorem n08085 : Solved ⟨7,0x4812110a093807,3,0x1000100000000000000000000⟩ :=
  smaller 0x6534201 0x6210543 6 (by decide +kernel)
theorem n08086 : Solved ⟨7,0x5012110a093807,3,0x1000000000000000000000000⟩ :=
  smaller 0x6325410 0x6534210 6 (by decide +kernel)
theorem n08087 : Solved ⟨7,0x6012110a093807,3,0x0⟩ :=
  smaller 0x6534201 0x6210543 6 (by decide +kernel)
theorem n08030 : Solved ⟨6,0x12110a093807,4,0x1000101160000001600100000⟩ :=
  fork (s:=⟨6,0x12110a093807,4,0x1000101160000001600100000⟩) (includeChild 20 n08031 (includeChild 33 n08032 (includeChild 34 n08033 (includeChild 36 n08034 (includeChild 65 n08058 (includeChild 66 n08080 (includeChild 68 n08081 (includeChild 72 n08085 (includeChild 80 n08086 (includeChild 96 n08087 (noneLeft _))))))))))) (by decide +kernel)
theorem n08089 : Solved ⟨7,0x2114110a093807,3,0x1000101160000001400000000⟩ :=
  smaller 0x5364201 0x6210543 4 (by decide +kernel)
theorem n08093 : Solved ⟨10,0x4241242214110a093807,0,0x1000101100000000000000000⟩ :=
  identify 96 0xfeabcd9857324601 0x6234510 (by decide +kernel)
theorem n08094 : Solved ⟨10,0x4441242214110a093807,0,0x1000101000000000000000000⟩ :=
  smaller 0x9867325410 0x6534120 9 (by decide +kernel)
theorem n08095 : Solved ⟨10,0x4841242214110a093807,0,0x1000100000000000000000000⟩ :=
  identify 110 0xfeacdb9863547201 0x6145230 (by decide +kernel)
theorem n08096 : Solved ⟨10,0x5041242214110a093807,0,0x1000000000000000000000000⟩ :=
  smaller 0x9867325410 0x6534120 9 (by decide +kernel)
theorem n08097 : Solved ⟨10,0x6041242214110a093807,0,0x0⟩ :=
  identify 109 0xfebcda9857324601 0x6234150 (by decide +kernel)
theorem n08092 : Solved ⟨9,0x41242214110a093807,1,0x1000101140000000000000000⟩ :=
  fork (s:=⟨9,0x41242214110a093807,1,0x1000101140000000000000000⟩) (includeChild 66 n08093 (includeChild 68 n08094 (includeChild 72 n08095 (includeChild 80 n08096 (includeChild 96 n08097 (noneLeft _)))))) (by decide +kernel)
theorem n08098 : Solved ⟨9,0x42242214110a093807,1,0x1000101100000000000000000⟩ :=
  smaller 0x854762310 0x6453201 8 (by decide +kernel)
theorem n08099 : Solved ⟨9,0x44242214110a093807,1,0x1000101000000000000000000⟩ :=
  smaller 0x867325410 0x6534120 8 (by decide +kernel)
theorem n08100 : Solved ⟨9,0x48242214110a093807,1,0x1000100000000000000000000⟩ :=
  smaller 0x875634201 0x6210543 8 (by decide +kernel)
theorem n08101 : Solved ⟨9,0x50242214110a093807,1,0x1000000000000000000000000⟩ :=
  smaller 0x867325410 0x6534120 8 (by decide +kernel)
theorem n08102 : Solved ⟨9,0x60242214110a093807,1,0x0⟩ :=
  smaller 0x854762310 0x6453201 8 (by decide +kernel)
theorem n08091 : Solved ⟨8,0x242214110a093807,2,0x1000101160000000000000000⟩ :=
  fork (s:=⟨8,0x242214110a093807,2,0x1000101160000000000000000⟩) (includeChild 65 n08092 (includeChild 66 n08098 (includeChild 68 n08099 (includeChild 72 n08100 (includeChild 80 n08101 (includeChild 96 n08102 (noneLeft _))))))) (by decide +kernel)
theorem n08105 : Solved ⟨10,0x4442412214110a093807,0,0x1000101000000000000000000⟩ :=
  identify 816 0xedfabc6978523410 0x5623401 (by decide +kernel)
theorem n08106 : Solved ⟨10,0x4842412214110a093807,0,0x1000100000000000000000000⟩ :=
  identify 589 0xbaedfc5697842301 0x2564301 (by decide +kernel)
theorem n08107 : Solved ⟨10,0x5042412214110a093807,0,0x1000000000000000000000000⟩ :=
  identify 372 0xbaedfc5697823401 0x2563401 (by decide +kernel)
theorem n08108 : Solved ⟨10,0x6042412214110a093807,0,0x0⟩ :=
  identify 351 0xbafced5978236401 0x2635401 (by decide +kernel)
theorem n08104 : Solved ⟨9,0x42412214110a093807,1,0x1000101100000000000000000⟩ :=
  fork (s:=⟨9,0x42412214110a093807,1,0x1000101100000000000000000⟩) (includeChild 68 n08105 (includeChild 72 n08106 (includeChild 80 n08107 (includeChild 96 n08108 (noneLeft _))))) (by decide +kernel)
theorem n08110 : Solved ⟨10,0x4844412214110a093807,0,0x1000100000000000000000000⟩ :=
  identify 635 0xedfbac6879534210 0x5621403 (by decide +kernel)
theorem n08111 : Solved ⟨10,0x5044412214110a093807,0,0x1000000000000000000000000⟩ :=
  identify 634 0xedfbac6879532410 0x5621304 (by decide +kernel)
theorem n08112 : Solved ⟨10,0x6044412214110a093807,0,0x0⟩ :=
  identify 295 0xfadceb9873654201 0x6143520 (by decide +kernel)
theorem n08109 : Solved ⟨9,0x44412214110a093807,1,0x1000101000000000000000000⟩ :=
  fork (s:=⟨9,0x44412214110a093807,1,0x1000101000000000000000000⟩) (includeChild 72 n08110 (includeChild 80 n08111 (includeChild 96 n08112 (noneLeft _)))) (by decide +kernel)
theorem n08114 : Solved ⟨10,0x5048412214110a093807,0,0x1000000000000000000000000⟩ :=
  smaller 0x7985634201 0x6210543 8 (by decide +kernel)
theorem n08115 : Solved ⟨10,0x6048412214110a093807,0,0x0⟩ :=
  smaller 0x7985634201 0x6210543 8 (by decide +kernel)
theorem n08113 : Solved ⟨9,0x48412214110a093807,1,0x1000100000000000000000000⟩ :=
  fork (s:=⟨9,0x48412214110a093807,1,0x1000100000000000000000000⟩) (includeChild 80 n08114 (includeChild 96 n08115 (noneLeft _))) (by decide +kernel)
theorem n08117 : Solved ⟨10,0x6050412214110a093807,0,0x0⟩ :=
  identify 440 0xcbfdea5987326401 0x2635140 (by decide +kernel)
theorem n08116 : Solved ⟨9,0x50412214110a093807,1,0x1000000000000000000000000⟩ :=
  fork (s:=⟨9,0x50412214110a093807,1,0x1000000000000000000000000⟩) (includeChild 96 n08117 (noneLeft _)) (by decide +kernel)
theorem n08118 : Solved ⟨9,0x60412214110a093807,1,0x0⟩ :=
  fork (s:=⟨9,0x60412214110a093807,1,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n08103 : Solved ⟨8,0x412214110a093807,2,0x1000101140000000000000000⟩ :=
  fork (s:=⟨8,0x412214110a093807,2,0x1000101140000000000000000⟩) (includeChild 66 n08104 (includeChild 68 n08109 (includeChild 72 n08113 (includeChild 80 n08116 (includeChild 96 n08118 (noneLeft _)))))) (by decide +kernel)
theorem n08121 : Solved ⟨10,0x4844422214110a093807,0,0x1000100000000000000000000⟩ :=
  smaller 0x8795634201 0x6210543 7 (by decide +kernel)
theorem n08122 : Solved ⟨10,0x5044422214110a093807,0,0x1000000000000000000000000⟩ :=
  identify 439 0xedfabc6879245310 0x5602314 (by decide +kernel)
theorem n08123 : Solved ⟨10,0x6044422214110a093807,0,0x0⟩ :=
  identify 318 0xfacdeb9872435601 0x6034521 (by decide +kernel)
theorem n08120 : Solved ⟨9,0x44422214110a093807,1,0x1000101000000000000000000⟩ :=
  fork (s:=⟨9,0x44422214110a093807,1,0x1000101000000000000000000⟩) (includeChild 72 n08121 (includeChild 80 n08122 (includeChild 96 n08123 (noneLeft _)))) (by decide +kernel)
theorem n08124 : Solved ⟨9,0x48422214110a093807,1,0x1000100000000000000000000⟩ :=
  smaller 0x785634201 0x6210543 7 (by decide +kernel)
theorem n08126 : Solved ⟨10,0x6050422214110a093807,0,0x0⟩ :=
  smaller 0x7985634201 0x6210543 8 (by decide +kernel)
theorem n08125 : Solved ⟨9,0x50422214110a093807,1,0x1000000000000000000000000⟩ :=
  fork (s:=⟨9,0x50422214110a093807,1,0x1000000000000000000000000⟩) (includeChild 96 n08126 (noneLeft _)) (by decide +kernel)
theorem n08127 : Solved ⟨9,0x60422214110a093807,1,0x0⟩ :=
  fork (s:=⟨9,0x60422214110a093807,1,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n08119 : Solved ⟨8,0x422214110a093807,2,0x1000101100000000000000000⟩ :=
  fork (s:=⟨8,0x422214110a093807,2,0x1000101100000000000000000⟩) (includeChild 68 n08120 (includeChild 72 n08124 (includeChild 80 n08125 (includeChild 96 n08127 (noneLeft _))))) (by decide +kernel)
theorem n08129 : Solved ⟨9,0x48442214110a093807,1,0x1000100000000000000000000⟩ :=
  smaller 0x785634201 0x6210543 7 (by decide +kernel)
theorem n08130 : Solved ⟨9,0x50442214110a093807,1,0x1000000000000000000000000⟩ :=
  smaller 0x785634201 0x6210543 7 (by decide +kernel)
theorem n08131 : Solved ⟨9,0x60442214110a093807,1,0x0⟩ :=
  fork (s:=⟨9,0x60442214110a093807,1,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n08128 : Solved ⟨8,0x442214110a093807,2,0x1000101000000000000000000⟩ :=
  fork (s:=⟨8,0x442214110a093807,2,0x1000101000000000000000000⟩) (includeChild 72 n08129 (includeChild 80 n08130 (includeChild 96 n08131 (noneLeft _)))) (by decide +kernel)
theorem n08132 : Solved ⟨8,0x482214110a093807,2,0x1000100000000000000000000⟩ :=
  smaller 0x75634201 0x6210543 7 (by decide +kernel)
theorem n08133 : Solved ⟨8,0x502214110a093807,2,0x1000000000000000000000000⟩ :=
  smaller 0x75634201 0x6210543 7 (by decide +kernel)
theorem n08134 : Solved ⟨8,0x602214110a093807,2,0x0⟩ :=
  smaller 0x75634201 0x6210543 7 (by decide +kernel)
theorem n08090 : Solved ⟨7,0x2214110a093807,3,0x1000101160000001000000000⟩ :=
  fork (s:=⟨7,0x2214110a093807,3,0x1000101160000001000000000⟩) (includeChild 36 n08091 (includeChild 65 n08103 (includeChild 66 n08119 (includeChild 68 n08128 (includeChild 72 n08132 (includeChild 80 n08133 (includeChild 96 n08134 (noneLeft _)))))))) (by decide +kernel)
theorem n08135 : Solved ⟨7,0x2414110a093807,3,0x1000101160000000000000000⟩ :=
  smaller 0x6325410 0x6534120 6 (by decide +kernel)
theorem n08139 : Solved ⟨10,0x4844424114110a093807,0,0x1000100000000000000000000⟩ :=
  identify 706 0xfedabc7358469210 0x5124603 (by decide +kernel)
theorem n08140 : Solved ⟨10,0x5044424114110a093807,0,0x1000000000000000000000000⟩ :=
  smaller 0x9786325410 0x6534120 9 (by decide +kernel)
theorem n08141 : Solved ⟨10,0x6044424114110a093807,0,0x0⟩ :=
  identify 827 0xfebacd9583724610 0x5213406 (by decide +kernel)
theorem n08138 : Solved ⟨9,0x44424114110a093807,1,0x1000101000000000000000000⟩ :=
  fork (s:=⟨9,0x44424114110a093807,1,0x1000101000000000000000000⟩) (includeChild 72 n08139 (includeChild 80 n08140 (includeChild 96 n08141 (noneLeft _)))) (by decide +kernel)
theorem n08143 : Solved ⟨10,0x5048424114110a093807,0,0x1000000000000000000000000⟩ :=
  identify 223 0xfedcba5736892410 0x5216034 (by decide +kernel)
theorem n08144 : Solved ⟨10,0x6048424114110a093807,0,0x0⟩ :=
  identify 746 0xfecbad9573462810 0x5214063 (by decide +kernel)
theorem n08142 : Solved ⟨9,0x48424114110a093807,1,0x1000100000000000000000000⟩ :=
  fork (s:=⟨9,0x48424114110a093807,1,0x1000100000000000000000000⟩) (includeChild 80 n08143 (includeChild 96 n08144 (noneLeft _))) (by decide +kernel)
theorem n08146 : Solved ⟨10,0x6050424114110a093807,0,0x0⟩ :=
  identify 741 0xcbfeda5932786401 0x2531640 (by decide +kernel)
theorem n08145 : Solved ⟨9,0x50424114110a093807,1,0x1000000000000000000000000⟩ :=
  fork (s:=⟨9,0x50424114110a093807,1,0x1000000000000000000000000⟩) (includeChild 96 n08146 (noneLeft _)) (by decide +kernel)
theorem n08147 : Solved ⟨9,0x60424114110a093807,1,0x0⟩ :=
  fork (s:=⟨9,0x60424114110a093807,1,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n08137 : Solved ⟨8,0x424114110a093807,2,0x1000101100000000000000000⟩ :=
  fork (s:=⟨8,0x424114110a093807,2,0x1000101100000000000000000⟩) (includeChild 68 n08138 (includeChild 72 n08142 (includeChild 80 n08145 (includeChild 96 n08147 (noneLeft _))))) (by decide +kernel)
theorem n08148 : Solved ⟨8,0x444114110a093807,2,0x1000101000000000000000000⟩ :=
  smaller 0x76325410 0x6534120 7 (by decide +kernel)
theorem n08151 : Solved ⟨10,0x6050484114110a093807,0,0x0⟩ :=
  identify 402 0xfedcba9536247810 0x5210634 (by decide +kernel)
theorem n08150 : Solved ⟨9,0x50484114110a093807,1,0x1000000000000000000000000⟩ :=
  fork (s:=⟨9,0x50484114110a093807,1,0x1000000000000000000000000⟩) (includeChild 96 n08151 (noneLeft _)) (by decide +kernel)
theorem n08152 : Solved ⟨9,0x60484114110a093807,1,0x0⟩ :=
  fork (s:=⟨9,0x60484114110a093807,1,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n08149 : Solved ⟨8,0x484114110a093807,2,0x1000100000000000000000000⟩ :=
  fork (s:=⟨8,0x484114110a093807,2,0x1000100000000000000000000⟩) (includeChild 80 n08150 (includeChild 96 n08152 (noneLeft _))) (by decide +kernel)
theorem n08153 : Solved ⟨8,0x504114110a093807,2,0x1000000000000000000000000⟩ :=
  smaller 0x76325410 0x6534120 7 (by decide +kernel)
theorem n08154 : Solved ⟨8,0x604114110a093807,2,0x0⟩ :=
  fork (s:=⟨8,0x604114110a093807,2,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n08136 : Solved ⟨7,0x4114110a093807,3,0x1000101140000000000000000⟩ :=
  fork (s:=⟨7,0x4114110a093807,3,0x1000101140000000000000000⟩) (includeChild 66 n08137 (includeChild 68 n08148 (includeChild 72 n08149 (includeChild 80 n08153 (includeChild 96 n08154 (noneLeft _)))))) (by decide +kernel)
theorem n08158 : Solved ⟨10,0x5048444214110a093807,0,0x1000000000000000000000000⟩ :=
  identify 225 0xfedacb2475638910 0x5021634 (by decide +kernel)
theorem n08159 : Solved ⟨10,0x6048444214110a093807,0,0x0⟩ :=
  identify 499 0xfebacd9634257810 0x5102463 (by decide +kernel)
theorem n08157 : Solved ⟨9,0x48444214110a093807,1,0x1000100000000000000000000⟩ :=
  fork (s:=⟨9,0x48444214110a093807,1,0x1000100000000000000000000⟩) (includeChild 80 n08158 (includeChild 96 n08159 (noneLeft _))) (by decide +kernel)
theorem n08160 : Solved ⟨9,0x50444214110a093807,1,0x1000000000000000000000000⟩ :=
  smaller 0x867325410 0x6534120 8 (by decide +kernel)
theorem n08161 : Solved ⟨9,0x60444214110a093807,1,0x0⟩ :=
  fork (s:=⟨9,0x60444214110a093807,1,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n08156 : Solved ⟨8,0x444214110a093807,2,0x1000101000000000000000000⟩ :=
  fork (s:=⟨8,0x444214110a093807,2,0x1000101000000000000000000⟩) (includeChild 72 n08157 (includeChild 80 n08160 (includeChild 96 n08161 (noneLeft _)))) (by decide +kernel)
theorem n08164 : Solved ⟨10,0x6050484214110a093807,0,0x0⟩ :=
  identify 403 0xfedcab9524637810 0x5201634 (by decide +kernel)
theorem n08163 : Solved ⟨9,0x50484214110a093807,1,0x1000000000000000000000000⟩ :=
  fork (s:=⟨9,0x50484214110a093807,1,0x1000000000000000000000000⟩) (includeChild 96 n08164 (noneLeft _)) (by decide +kernel)
theorem n08165 : Solved ⟨9,0x60484214110a093807,1,0x0⟩ :=
  fork (s:=⟨9,0x60484214110a093807,1,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n08162 : Solved ⟨8,0x484214110a093807,2,0x1000100000000000000000000⟩ :=
  fork (s:=⟨8,0x484214110a093807,2,0x1000100000000000000000000⟩) (includeChild 80 n08163 (includeChild 96 n08165 (noneLeft _))) (by decide +kernel)
theorem n08167 : Solved ⟨9,0x60504214110a093807,1,0x0⟩ :=
  fork (s:=⟨9,0x60504214110a093807,1,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n08166 : Solved ⟨8,0x504214110a093807,2,0x1000000000000000000000000⟩ :=
  fork (s:=⟨8,0x504214110a093807,2,0x1000000000000000000000000⟩) (includeChild 96 n08167 (noneLeft _)) (by decide +kernel)
theorem n08168 : Solved ⟨8,0x604214110a093807,2,0x0⟩ :=
  fork (s:=⟨8,0x604214110a093807,2,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n08155 : Solved ⟨7,0x4214110a093807,3,0x1000101100000000000000000⟩ :=
  fork (s:=⟨7,0x4214110a093807,3,0x1000101100000000000000000⟩) (includeChild 68 n08156 (includeChild 72 n08162 (includeChild 80 n08166 (includeChild 96 n08168 (noneLeft _))))) (by decide +kernel)
theorem n08169 : Solved ⟨7,0x4414110a093807,3,0x1000101000000000000000000⟩ :=
  smaller 0x6325410 0x6534120 6 (by decide +kernel)
theorem n08172 : Solved ⟨9,0x60504814110a093807,1,0x0⟩ :=
  fork (s:=⟨9,0x60504814110a093807,1,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n08171 : Solved ⟨8,0x504814110a093807,2,0x1000000000000000000000000⟩ :=
  fork (s:=⟨8,0x504814110a093807,2,0x1000000000000000000000000⟩) (includeChild 96 n08172 (noneLeft _)) (by decide +kernel)
theorem n08173 : Solved ⟨8,0x604814110a093807,2,0x0⟩ :=
  fork (s:=⟨8,0x604814110a093807,2,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n08170 : Solved ⟨7,0x4814110a093807,3,0x1000100000000000000000000⟩ :=
  fork (s:=⟨7,0x4814110a093807,3,0x1000100000000000000000000⟩) (includeChild 80 n08171 (includeChild 96 n08173 (noneLeft _))) (by decide +kernel)
theorem n08174 : Solved ⟨7,0x5014110a093807,3,0x1000000000000000000000000⟩ :=
  smaller 0x6325410 0x6534120 6 (by decide +kernel)
theorem n08175 : Solved ⟨7,0x6014110a093807,3,0x0⟩ :=
  fork (s:=⟨7,0x6014110a093807,3,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n08088 : Solved ⟨6,0x14110a093807,4,0x1000101160000001600000000⟩ :=
  fork (s:=⟨6,0x14110a093807,4,0x1000101160000001600000000⟩) (includeChild 33 n08089 (includeChild 34 n08090 (includeChild 36 n08135 (includeChild 65 n08136 (includeChild 66 n08155 (includeChild 68 n08169 (includeChild 72 n08170 (includeChild 80 n08174 (includeChild 96 n08175 (noneLeft _)))))))))) (by decide +kernel)
theorem n08176 : Solved ⟨6,0x21110a093807,4,0x1000101160000001400000000⟩ :=
  smaller 0x354201 0x6210543 4 (by decide +kernel)
theorem n08177 : Solved ⟨6,0x22110a093807,4,0x1000101160000001000000000⟩ :=
  smaller 0x534201 0x6210543 5 (by decide +kernel)
theorem n08182 : Solved ⟨10,0x4844424124110a093807,0,0x1000100000000000000000000⟩ :=
  identify 999 0xdcfeab4573869210 0x4512603 (by decide +kernel)
theorem n08183 : Solved ⟨10,0x5044424124110a093807,0,0x1000000000000000000000000⟩ :=
  identify 880 0xfeabdc5378942610 0x5124360 (by decide +kernel)
theorem n08184 : Solved ⟨10,0x6044424124110a093807,0,0x0⟩ :=
  identify 826 0xedbacf4583729610 0x4213560 (by decide +kernel)
theorem n08181 : Solved ⟨9,0x44424124110a093807,1,0x1000101000000000000000000⟩ :=
  fork (s:=⟨9,0x44424124110a093807,1,0x1000101000000000000000000⟩) (includeChild 72 n08182 (includeChild 80 n08183 (includeChild 96 n08184 (noneLeft _)))) (by decide +kernel)
theorem n08186 : Solved ⟨10,0x5048424124110a093807,0,0x1000000000000000000000000⟩ :=
  identify 967 0xcbfeda5947386201 0x2541630 (by decide +kernel)
theorem n08187 : Solved ⟨10,0x6048424124110a093807,0,0x0⟩ :=
  identify 742 0xedcbaf4573968210 0x4215603 (by decide +kernel)
theorem n08185 : Solved ⟨9,0x48424124110a093807,1,0x1000100000000000000000000⟩ :=
  fork (s:=⟨9,0x48424124110a093807,1,0x1000100000000000000000000⟩) (includeChild 80 n08186 (includeChild 96 n08187 (noneLeft _))) (by decide +kernel)
theorem n08189 : Solved ⟨10,0x6050424124110a093807,0,0x0⟩ :=
  identify 658 0xcbedfa5843297601 0x2435160 (by decide +kernel)
theorem n08188 : Solved ⟨9,0x50424124110a093807,1,0x1000000000000000000000000⟩ :=
  fork (s:=⟨9,0x50424124110a093807,1,0x1000000000000000000000000⟩) (includeChild 96 n08189 (noneLeft _)) (by decide +kernel)
theorem n08190 : Solved ⟨9,0x60424124110a093807,1,0x0⟩ :=
  fork (s:=⟨9,0x60424124110a093807,1,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n08180 : Solved ⟨8,0x424124110a093807,2,0x1000101100000000000000000⟩ :=
  fork (s:=⟨8,0x424124110a093807,2,0x1000101100000000000000000⟩) (includeChild 68 n08181 (includeChild 72 n08185 (includeChild 80 n08188 (includeChild 96 n08190 (noneLeft _))))) (by decide +kernel)
theorem n08193 : Solved ⟨10,0x5048444124110a093807,0,0x1000000000000000000000000⟩ :=
  smaller 0x7698534201 0x6210543 7 (by decide +kernel)
theorem n08194 : Solved ⟨10,0x6048444124110a093807,0,0x0⟩ :=
  identify 739 0xbaedfc3459786201 0x1452630 (by decide +kernel)
theorem n08192 : Solved ⟨9,0x48444124110a093807,1,0x1000100000000000000000000⟩ :=
  fork (s:=⟨9,0x48444124110a093807,1,0x1000100000000000000000000⟩) (includeChild 80 n08193 (includeChild 96 n08194 (noneLeft _))) (by decide +kernel)
theorem n08196 : Solved ⟨10,0x6050444124110a093807,0,0x0⟩ :=
  identify 659 0xbaefdc3845927601 0x1453260 (by decide +kernel)
theorem n08195 : Solved ⟨9,0x50444124110a093807,1,0x1000000000000000000000000⟩ :=
  fork (s:=⟨9,0x50444124110a093807,1,0x1000000000000000000000000⟩) (includeChild 96 n08196 (noneLeft _)) (by decide +kernel)
theorem n08197 : Solved ⟨9,0x60444124110a093807,1,0x0⟩ :=
  fork (s:=⟨9,0x60444124110a093807,1,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n08191 : Solved ⟨8,0x444124110a093807,2,0x1000101000000000000000000⟩ :=
  fork (s:=⟨8,0x444124110a093807,2,0x1000101000000000000000000⟩) (includeChild 72 n08192 (includeChild 80 n08195 (includeChild 96 n08197 (noneLeft _)))) (by decide +kernel)
theorem n08199 : Solved ⟨9,0x50484124110a093807,1,0x1000000000000000000000000⟩ :=
  smaller 0x687534201 0x6210543 7 (by decide +kernel)
theorem n08200 : Solved ⟨9,0x60484124110a093807,1,0x0⟩ :=
  smaller 0x687534201 0x6210543 7 (by decide +kernel)
theorem n08198 : Solved ⟨8,0x484124110a093807,2,0x1000100000000000000000000⟩ :=
  fork (s:=⟨8,0x484124110a093807,2,0x1000100000000000000000000⟩) (includeChild 80 n08199 (includeChild 96 n08200 (noneLeft _))) (by decide +kernel)
theorem n08202 : Solved ⟨9,0x60504124110a093807,1,0x0⟩ :=
  fork (s:=⟨9,0x60504124110a093807,1,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n08201 : Solved ⟨8,0x504124110a093807,2,0x1000000000000000000000000⟩ :=
  fork (s:=⟨8,0x504124110a093807,2,0x1000000000000000000000000⟩) (includeChild 96 n08202 (noneLeft _)) (by decide +kernel)
theorem n08203 : Solved ⟨8,0x604124110a093807,2,0x0⟩ :=
  fork (s:=⟨8,0x604124110a093807,2,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n08179 : Solved ⟨7,0x4124110a093807,3,0x1000101140000000000000000⟩ :=
  fork (s:=⟨7,0x4124110a093807,3,0x1000101140000000000000000⟩) (includeChild 66 n08180 (includeChild 68 n08191 (includeChild 72 n08198 (includeChild 80 n08201 (includeChild 96 n08203 (noneLeft _)))))) (by decide +kernel)
theorem n08206 : Solved ⟨9,0x48444224110a093807,1,0x1000100000000000000000000⟩ :=
  smaller 0x768534201 0x6210543 6 (by decide +kernel)
theorem n08208 : Solved ⟨10,0x6050444224110a093807,0,0x0⟩ :=
  identify 681 0xbefdca3648592701 0x1453206 (by decide +kernel)
theorem n08207 : Solved ⟨9,0x50444224110a093807,1,0x1000000000000000000000000⟩ :=
  fork (s:=⟨9,0x50444224110a093807,1,0x1000000000000000000000000⟩) (includeChild 96 n08208 (noneLeft _)) (by decide +kernel)
theorem n08209 : Solved ⟨9,0x60444224110a093807,1,0x0⟩ :=
  fork (s:=⟨9,0x60444224110a093807,1,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n08205 : Solved ⟨8,0x444224110a093807,2,0x1000101000000000000000000⟩ :=
  fork (s:=⟨8,0x444224110a093807,2,0x1000101000000000000000000⟩) (includeChild 72 n08206 (includeChild 80 n08207 (includeChild 96 n08209 (noneLeft _)))) (by decide +kernel)
theorem n08210 : Solved ⟨8,0x484224110a093807,2,0x1000100000000000000000000⟩ :=
  smaller 0x67534201 0x6210543 6 (by decide +kernel)
theorem n08212 : Solved ⟨9,0x60504224110a093807,1,0x0⟩ :=
  smaller 0x687534201 0x6210543 7 (by decide +kernel)
theorem n08211 : Solved ⟨8,0x504224110a093807,2,0x1000000000000000000000000⟩ :=
  fork (s:=⟨8,0x504224110a093807,2,0x1000000000000000000000000⟩) (includeChild 96 n08212 (noneLeft _)) (by decide +kernel)
theorem n08213 : Solved ⟨8,0x604224110a093807,2,0x0⟩ :=
  fork (s:=⟨8,0x604224110a093807,2,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n08204 : Solved ⟨7,0x4224110a093807,3,0x1000101100000000000000000⟩ :=
  fork (s:=⟨7,0x4224110a093807,3,0x1000101100000000000000000⟩) (includeChild 68 n08205 (includeChild 72 n08210 (includeChild 80 n08211 (includeChild 96 n08213 (noneLeft _))))) (by decide +kernel)
theorem n08215 : Solved ⟨8,0x484424110a093807,2,0x1000100000000000000000000⟩ :=
  smaller 0x67534201 0x6210543 6 (by decide +kernel)
theorem n08216 : Solved ⟨8,0x504424110a093807,2,0x1000000000000000000000000⟩ :=
  smaller 0x67534201 0x6210543 6 (by decide +kernel)
theorem n08217 : Solved ⟨8,0x604424110a093807,2,0x0⟩ :=
  fork (s:=⟨8,0x604424110a093807,2,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n08214 : Solved ⟨7,0x4424110a093807,3,0x1000101000000000000000000⟩ :=
  fork (s:=⟨7,0x4424110a093807,3,0x1000101000000000000000000⟩) (includeChild 72 n08215 (includeChild 80 n08216 (includeChild 96 n08217 (noneLeft _)))) (by decide +kernel)
theorem n08218 : Solved ⟨7,0x4824110a093807,3,0x1000100000000000000000000⟩ :=
  smaller 0x6534201 0x6210543 6 (by decide +kernel)
theorem n08219 : Solved ⟨7,0x5024110a093807,3,0x1000000000000000000000000⟩ :=
  smaller 0x6534201 0x6210543 6 (by decide +kernel)
theorem n08220 : Solved ⟨7,0x6024110a093807,3,0x0⟩ :=
  smaller 0x6534201 0x6210543 6 (by decide +kernel)
theorem n08178 : Solved ⟨6,0x24110a093807,4,0x1000101160000000000000000⟩ :=
  fork (s:=⟨6,0x24110a093807,4,0x1000101160000000000000000⟩) (includeChild 65 n08179 (includeChild 66 n08204 (includeChild 68 n08214 (includeChild 72 n08218 (includeChild 80 n08219 (includeChild 96 n08220 (noneLeft _))))))) (by decide +kernel)
theorem n08225 : Solved ⟨10,0x5048444241110a093807,0,0x1000000000000000000000000⟩ :=
  overfull 6 (by decide +kernel)
theorem n08226 : Solved ⟨10,0x6048444241110a093807,0,0x0⟩ :=
  overfull 6 (by decide +kernel)
theorem n08224 : Solved ⟨9,0x48444241110a093807,1,0x1000100000000000000000000⟩ :=
  fork (s:=⟨9,0x48444241110a093807,1,0x1000100000000000000000000⟩) (includeChild 80 n08225 (includeChild 96 n08226 (noneLeft _))) (by decide +kernel)
theorem n08228 : Solved ⟨10,0x6050444241110a093807,0,0x0⟩ :=
  overfull 6 (by decide +kernel)
theorem n08227 : Solved ⟨9,0x50444241110a093807,1,0x1000000000000000000000000⟩ :=
  fork (s:=⟨9,0x50444241110a093807,1,0x1000000000000000000000000⟩) (includeChild 96 n08228 (noneLeft _)) (by decide +kernel)
theorem n08229 : Solved ⟨9,0x60444241110a093807,1,0x0⟩ :=
  fork (s:=⟨9,0x60444241110a093807,1,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n08223 : Solved ⟨8,0x444241110a093807,2,0x1000101000000000000000000⟩ :=
  fork (s:=⟨8,0x444241110a093807,2,0x1000101000000000000000000⟩) (includeChild 72 n08224 (includeChild 80 n08227 (includeChild 96 n08229 (noneLeft _)))) (by decide +kernel)
theorem n08232 : Solved ⟨10,0x6050484241110a093807,0,0x0⟩ :=
  overfull 6 (by decide +kernel)
theorem n08231 : Solved ⟨9,0x50484241110a093807,1,0x1000000000000000000000000⟩ :=
  fork (s:=⟨9,0x50484241110a093807,1,0x1000000000000000000000000⟩) (includeChild 96 n08232 (noneLeft _)) (by decide +kernel)
theorem n08233 : Solved ⟨9,0x60484241110a093807,1,0x0⟩ :=
  fork (s:=⟨9,0x60484241110a093807,1,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n08230 : Solved ⟨8,0x484241110a093807,2,0x1000100000000000000000000⟩ :=
  fork (s:=⟨8,0x484241110a093807,2,0x1000100000000000000000000⟩) (includeChild 80 n08231 (includeChild 96 n08233 (noneLeft _))) (by decide +kernel)
theorem n08235 : Solved ⟨9,0x60504241110a093807,1,0x0⟩ :=
  fork (s:=⟨9,0x60504241110a093807,1,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n08234 : Solved ⟨8,0x504241110a093807,2,0x1000000000000000000000000⟩ :=
  fork (s:=⟨8,0x504241110a093807,2,0x1000000000000000000000000⟩) (includeChild 96 n08235 (noneLeft _)) (by decide +kernel)
theorem n08236 : Solved ⟨8,0x604241110a093807,2,0x0⟩ :=
  fork (s:=⟨8,0x604241110a093807,2,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n08222 : Solved ⟨7,0x4241110a093807,3,0x1000101100000000000000000⟩ :=
  fork (s:=⟨7,0x4241110a093807,3,0x1000101100000000000000000⟩) (includeChild 68 n08223 (includeChild 72 n08230 (includeChild 80 n08234 (includeChild 96 n08236 (noneLeft _))))) (by decide +kernel)
theorem n08239 : Solved ⟨9,0x50484441110a093807,1,0x1000000000000000000000000⟩ :=
  smaller 0x658734201 0x6210543 6 (by decide +kernel)
theorem n08240 : Solved ⟨9,0x60484441110a093807,1,0x0⟩ :=
  fork (s:=⟨9,0x60484441110a093807,1,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n08238 : Solved ⟨8,0x484441110a093807,2,0x1000100000000000000000000⟩ :=
  fork (s:=⟨8,0x484441110a093807,2,0x1000100000000000000000000⟩) (includeChild 80 n08239 (includeChild 96 n08240 (noneLeft _))) (by decide +kernel)
theorem n08242 : Solved ⟨9,0x60504441110a093807,1,0x0⟩ :=
  fork (s:=⟨9,0x60504441110a093807,1,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n08241 : Solved ⟨8,0x504441110a093807,2,0x1000000000000000000000000⟩ :=
  fork (s:=⟨8,0x504441110a093807,2,0x1000000000000000000000000⟩) (includeChild 96 n08242 (noneLeft _)) (by decide +kernel)
theorem n08243 : Solved ⟨8,0x604441110a093807,2,0x0⟩ :=
  fork (s:=⟨8,0x604441110a093807,2,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n08237 : Solved ⟨7,0x4441110a093807,3,0x1000101000000000000000000⟩ :=
  fork (s:=⟨7,0x4441110a093807,3,0x1000101000000000000000000⟩) (includeChild 72 n08238 (includeChild 80 n08241 (includeChild 96 n08243 (noneLeft _)))) (by decide +kernel)
theorem n08245 : Solved ⟨8,0x504841110a093807,2,0x1000000000000000000000000⟩ :=
  smaller 0x57634201 0x6210543 6 (by decide +kernel)
theorem n08246 : Solved ⟨8,0x604841110a093807,2,0x0⟩ :=
  smaller 0x57634201 0x6210543 6 (by decide +kernel)
theorem n08244 : Solved ⟨7,0x4841110a093807,3,0x1000100000000000000000000⟩ :=
  fork (s:=⟨7,0x4841110a093807,3,0x1000100000000000000000000⟩) (includeChild 80 n08245 (includeChild 96 n08246 (noneLeft _))) (by decide +kernel)
theorem n08248 : Solved ⟨8,0x605041110a093807,2,0x0⟩ :=
  fork (s:=⟨8,0x605041110a093807,2,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n08247 : Solved ⟨7,0x5041110a093807,3,0x1000000000000000000000000⟩ :=
  fork (s:=⟨7,0x5041110a093807,3,0x1000000000000000000000000⟩) (includeChild 96 n08248 (noneLeft _)) (by decide +kernel)
theorem n08249 : Solved ⟨7,0x6041110a093807,3,0x0⟩ :=
  fork (s:=⟨7,0x6041110a093807,3,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n08221 : Solved ⟨6,0x41110a093807,4,0x1000101140000000000000000⟩ :=
  fork (s:=⟨6,0x41110a093807,4,0x1000101140000000000000000⟩) (includeChild 66 n08222 (includeChild 68 n08237 (includeChild 72 n08244 (includeChild 80 n08247 (includeChild 96 n08249 (noneLeft _)))))) (by decide +kernel)
theorem n08252 : Solved ⟨8,0x484442110a093807,2,0x1000100000000000000000000⟩ :=
  smaller 0x65734201 0x6210543 5 (by decide +kernel)
theorem n08254 : Solved ⟨9,0x60504442110a093807,1,0x0⟩ :=
  fork (s:=⟨9,0x60504442110a093807,1,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n08253 : Solved ⟨8,0x504442110a093807,2,0x1000000000000000000000000⟩ :=
  fork (s:=⟨8,0x504442110a093807,2,0x1000000000000000000000000⟩) (includeChild 96 n08254 (noneLeft _)) (by decide +kernel)
theorem n08255 : Solved ⟨8,0x604442110a093807,2,0x0⟩ :=
  fork (s:=⟨8,0x604442110a093807,2,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n08251 : Solved ⟨7,0x4442110a093807,3,0x1000101000000000000000000⟩ :=
  fork (s:=⟨7,0x4442110a093807,3,0x1000101000000000000000000⟩) (includeChild 72 n08252 (includeChild 80 n08253 (includeChild 96 n08255 (noneLeft _)))) (by decide +kernel)
theorem n08256 : Solved ⟨7,0x4842110a093807,3,0x1000100000000000000000000⟩ :=
  smaller 0x5634201 0x6210543 5 (by decide +kernel)
theorem n08258 : Solved ⟨8,0x605042110a093807,2,0x0⟩ :=
  smaller 0x57634201 0x6210543 6 (by decide +kernel)
theorem n08257 : Solved ⟨7,0x5042110a093807,3,0x1000000000000000000000000⟩ :=
  fork (s:=⟨7,0x5042110a093807,3,0x1000000000000000000000000⟩) (includeChild 96 n08258 (noneLeft _)) (by decide +kernel)
theorem n08259 : Solved ⟨7,0x6042110a093807,3,0x0⟩ :=
  fork (s:=⟨7,0x6042110a093807,3,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n08250 : Solved ⟨6,0x42110a093807,4,0x1000101100000000000000000⟩ :=
  fork (s:=⟨6,0x42110a093807,4,0x1000101100000000000000000⟩) (includeChild 68 n08251 (includeChild 72 n08256 (includeChild 80 n08257 (includeChild 96 n08259 (noneLeft _))))) (by decide +kernel)
theorem n08261 : Solved ⟨7,0x4844110a093807,3,0x1000100000000000000000000⟩ :=
  smaller 0x5634201 0x6210543 5 (by decide +kernel)
theorem n08262 : Solved ⟨7,0x5044110a093807,3,0x1000000000000000000000000⟩ :=
  smaller 0x5634201 0x6210543 5 (by decide +kernel)
theorem n08263 : Solved ⟨7,0x6044110a093807,3,0x0⟩ :=
  fork (s:=⟨7,0x6044110a093807,3,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n08260 : Solved ⟨6,0x44110a093807,4,0x1000101000000000000000000⟩ :=
  fork (s:=⟨6,0x44110a093807,4,0x1000101000000000000000000⟩) (includeChild 72 n08261 (includeChild 80 n08262 (includeChild 96 n08263 (noneLeft _)))) (by decide +kernel)
theorem n08264 : Solved ⟨6,0x48110a093807,4,0x1000100000000000000000000⟩ :=
  smaller 0x534201 0x6210543 5 (by decide +kernel)
theorem n08265 : Solved ⟨6,0x50110a093807,4,0x1000000000000000000000000⟩ :=
  smaller 0x534201 0x6210543 5 (by decide +kernel)
theorem n08266 : Solved ⟨6,0x60110a093807,4,0x0⟩ :=
  smaller 0x534201 0x6210543 5 (by decide +kernel)
theorem n08029 : Solved ⟨5,0x110a093807,5,0x1000101160000001600140000⟩ :=
  fork (s:=⟨5,0x110a093807,5,0x1000101160000001600140000⟩) (includeChild 18 n08030 (includeChild 20 n08088 (includeChild 33 n08176 (includeChild 34 n08177 (includeChild 36 n08178 (includeChild 65 n08221 (includeChild 66 n08250 (includeChild 68 n08260 (includeChild 72 n08264 (includeChild 80 n08265 (includeChild 96 n08266 (noneLeft _)))))))))))) (by decide +kernel)
theorem n08267 : Solved ⟨5,0x120a093807,5,0x1000101160000001600100000⟩ :=
  smaller 0x42310 0x6543201 4 (by decide +kernel)
theorem n08269 : Solved ⟨6,0x21140a093807,4,0x1000101160000001400000000⟩ :=
  smaller 0x453210 0x6453210 4 (by decide +kernel)
theorem n08270 : Solved ⟨6,0x22140a093807,4,0x1000101160000001000000000⟩ :=
  smaller 0x453210 0x6453210 4 (by decide +kernel)
theorem n08275 : Solved ⟨10,0x4844424124140a093807,0,0x1000100000000000000000000⟩ :=
  identify 981 0xfedcba5473628910 0x5410623 (by decide +kernel)
theorem n08276 : Solved ⟨10,0x5044424124140a093807,0,0x1000000000000000000000000⟩ :=
  identify 825 0xfebadc5372694810 0x5104362 (by decide +kernel)
theorem n08277 : Solved ⟨10,0x6044424124140a093807,0,0x0⟩ :=
  smaller 0x9876453210 0x6453210 9 (by decide +kernel)
theorem n08274 : Solved ⟨9,0x44424124140a093807,1,0x1000101000000000000000000⟩ :=
  fork (s:=⟨9,0x44424124140a093807,1,0x1000101000000000000000000⟩) (includeChild 72 n08275 (includeChild 80 n08276 (includeChild 96 n08277 (noneLeft _)))) (by decide +kernel)
theorem n08279 : Solved ⟨10,0x5048424124140a093807,0,0x1000000000000000000000000⟩ :=
  identify 657 0xfebacd5736249810 0x5102463 (by decide +kernel)
theorem n08280 : Solved ⟨10,0x6048424124140a093807,0,0x0⟩ :=
  smaller 0x9876453210 0x6453210 9 (by decide +kernel)
theorem n08278 : Solved ⟨9,0x48424124140a093807,1,0x1000100000000000000000000⟩ :=
  fork (s:=⟨9,0x48424124140a093807,1,0x1000100000000000000000000⟩) (includeChild 80 n08279 (includeChild 96 n08280 (noneLeft _))) (by decide +kernel)
theorem n08282 : Solved ⟨10,0x6050424124140a093807,0,0x0⟩ :=
  identify 680 0xbfedac3759482601 0x1543026 (by decide +kernel)
theorem n08281 : Solved ⟨9,0x50424124140a093807,1,0x1000000000000000000000000⟩ :=
  fork (s:=⟨9,0x50424124140a093807,1,0x1000000000000000000000000⟩) (includeChild 96 n08282 (noneLeft _)) (by decide +kernel)
theorem n08283 : Solved ⟨9,0x60424124140a093807,1,0x0⟩ :=
  smaller 0x876453210 0x6453210 8 (by decide +kernel)
theorem n08273 : Solved ⟨8,0x424124140a093807,2,0x1000101100000000000000000⟩ :=
  fork (s:=⟨8,0x424124140a093807,2,0x1000101100000000000000000⟩) (includeChild 68 n08274 (includeChild 72 n08278 (includeChild 80 n08281 (includeChild 96 n08283 (noneLeft _))))) (by decide +kernel)
theorem n08286 : Solved ⟨10,0x5048444124140a093807,0,0x1000000000000000000000000⟩ :=
  identify 738 0xcbfeda3594628701 0x1540632 (by decide +kernel)
theorem n08287 : Solved ⟨10,0x6048444124140a093807,0,0x0⟩ :=
  smaller 0x9876453210 0x6453210 9 (by decide +kernel)
theorem n08285 : Solved ⟨9,0x48444124140a093807,1,0x1000100000000000000000000⟩ :=
  fork (s:=⟨9,0x48444124140a093807,1,0x1000100000000000000000000⟩) (includeChild 80 n08286 (includeChild 96 n08287 (noneLeft _))) (by decide +kernel)
theorem n08289 : Solved ⟨10,0x6050444124140a093807,0,0x0⟩ :=
  smaller 0x6798325401 0x6102354 7 (by decide +kernel)
theorem n08288 : Solved ⟨9,0x50444124140a093807,1,0x1000000000000000000000000⟩ :=
  fork (s:=⟨9,0x50444124140a093807,1,0x1000000000000000000000000⟩) (includeChild 96 n08289 (noneLeft _)) (by decide +kernel)
theorem n08290 : Solved ⟨9,0x60444124140a093807,1,0x0⟩ :=
  smaller 0x876453210 0x6453210 8 (by decide +kernel)
theorem n08284 : Solved ⟨8,0x444124140a093807,2,0x1000101000000000000000000⟩ :=
  fork (s:=⟨8,0x444124140a093807,2,0x1000101000000000000000000⟩) (includeChild 72 n08285 (includeChild 80 n08288 (includeChild 96 n08290 (noneLeft _)))) (by decide +kernel)
theorem n08292 : Solved ⟨9,0x50484124140a093807,1,0x1000000000000000000000000⟩ :=
  smaller 0x678325401 0x6102354 7 (by decide +kernel)
theorem n08293 : Solved ⟨9,0x60484124140a093807,1,0x0⟩ :=
  smaller 0x876453210 0x6453210 8 (by decide +kernel)
theorem n08291 : Solved ⟨8,0x484124140a093807,2,0x1000100000000000000000000⟩ :=
  fork (s:=⟨8,0x484124140a093807,2,0x1000100000000000000000000⟩) (includeChild 80 n08292 (includeChild 96 n08293 (noneLeft _))) (by decide +kernel)
theorem n08295 : Solved ⟨9,0x60504124140a093807,1,0x0⟩ :=
  smaller 0x687325401 0x6102354 7 (by decide +kernel)
theorem n08294 : Solved ⟨8,0x504124140a093807,2,0x1000000000000000000000000⟩ :=
  fork (s:=⟨8,0x504124140a093807,2,0x1000000000000000000000000⟩) (includeChild 96 n08295 (noneLeft _)) (by decide +kernel)
theorem n08296 : Solved ⟨8,0x604124140a093807,2,0x0⟩ :=
  smaller 0x76453210 0x6453210 7 (by decide +kernel)
theorem n08272 : Solved ⟨7,0x4124140a093807,3,0x1000101140000000000000000⟩ :=
  fork (s:=⟨7,0x4124140a093807,3,0x1000101140000000000000000⟩) (includeChild 66 n08273 (includeChild 68 n08284 (includeChild 72 n08291 (includeChild 80 n08294 (includeChild 96 n08296 (noneLeft _)))))) (by decide +kernel)
theorem n08297 : Solved ⟨7,0x4224140a093807,3,0x1000101100000000000000000⟩ :=
  smaller 0x6542310 0x6543201 6 (by decide +kernel)
theorem n08300 : Solved ⟨9,0x50484424140a093807,1,0x1000000000000000000000000⟩ :=
  smaller 0x678325401 0x6102354 6 (by decide +kernel)
theorem n08301 : Solved ⟨9,0x60484424140a093807,1,0x0⟩ :=
  smaller 0x876453210 0x6453210 8 (by decide +kernel)
theorem n08299 : Solved ⟨8,0x484424140a093807,2,0x1000100000000000000000000⟩ :=
  fork (s:=⟨8,0x484424140a093807,2,0x1000100000000000000000000⟩) (includeChild 80 n08300 (includeChild 96 n08301 (noneLeft _))) (by decide +kernel)
theorem n08302 : Solved ⟨8,0x504424140a093807,2,0x1000000000000000000000000⟩ :=
  smaller 0x67325401 0x6102354 6 (by decide +kernel)
theorem n08303 : Solved ⟨8,0x604424140a093807,2,0x0⟩ :=
  smaller 0x76453210 0x6453210 7 (by decide +kernel)
theorem n08298 : Solved ⟨7,0x4424140a093807,3,0x1000101000000000000000000⟩ :=
  fork (s:=⟨7,0x4424140a093807,3,0x1000101000000000000000000⟩) (includeChild 72 n08299 (includeChild 80 n08302 (includeChild 96 n08303 (noneLeft _)))) (by decide +kernel)
theorem n08304 : Solved ⟨7,0x4824140a093807,3,0x1000100000000000000000000⟩ :=
  smaller 0x6325401 0x6102354 6 (by decide +kernel)
theorem n08305 : Solved ⟨7,0x5024140a093807,3,0x1000000000000000000000000⟩ :=
  smaller 0x6325401 0x6102354 6 (by decide +kernel)
theorem n08306 : Solved ⟨7,0x6024140a093807,3,0x0⟩ :=
  smaller 0x6453210 0x6453210 6 (by decide +kernel)
theorem n08271 : Solved ⟨6,0x24140a093807,4,0x1000101160000000000000000⟩ :=
  fork (s:=⟨6,0x24140a093807,4,0x1000101160000000000000000⟩) (includeChild 65 n08272 (includeChild 66 n08297 (includeChild 68 n08298 (includeChild 72 n08304 (includeChild 80 n08305 (includeChild 96 n08306 (noneLeft _))))))) (by decide +kernel)
theorem n08311 : Solved ⟨10,0x5048444241140a093807,0,0x1000000000000000000000000⟩ :=
  overfull 6 (by decide +kernel)
theorem n08312 : Solved ⟨10,0x6048444241140a093807,0,0x0⟩ :=
  overfull 6 (by decide +kernel)
theorem n08310 : Solved ⟨9,0x48444241140a093807,1,0x1000100000000000000000000⟩ :=
  fork (s:=⟨9,0x48444241140a093807,1,0x1000100000000000000000000⟩) (includeChild 80 n08311 (includeChild 96 n08312 (noneLeft _))) (by decide +kernel)
theorem n08314 : Solved ⟨10,0x6050444241140a093807,0,0x0⟩ :=
  overfull 6 (by decide +kernel)
theorem n08313 : Solved ⟨9,0x50444241140a093807,1,0x1000000000000000000000000⟩ :=
  fork (s:=⟨9,0x50444241140a093807,1,0x1000000000000000000000000⟩) (includeChild 96 n08314 (noneLeft _)) (by decide +kernel)
theorem n08315 : Solved ⟨9,0x60444241140a093807,1,0x0⟩ :=
  fork (s:=⟨9,0x60444241140a093807,1,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n08309 : Solved ⟨8,0x444241140a093807,2,0x1000101000000000000000000⟩ :=
  fork (s:=⟨8,0x444241140a093807,2,0x1000101000000000000000000⟩) (includeChild 72 n08310 (includeChild 80 n08313 (includeChild 96 n08315 (noneLeft _)))) (by decide +kernel)
theorem n08318 : Solved ⟨10,0x6050484241140a093807,0,0x0⟩ :=
  overfull 6 (by decide +kernel)
theorem n08317 : Solved ⟨9,0x50484241140a093807,1,0x1000000000000000000000000⟩ :=
  fork (s:=⟨9,0x50484241140a093807,1,0x1000000000000000000000000⟩) (includeChild 96 n08318 (noneLeft _)) (by decide +kernel)
theorem n08319 : Solved ⟨9,0x60484241140a093807,1,0x0⟩ :=
  fork (s:=⟨9,0x60484241140a093807,1,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n08316 : Solved ⟨8,0x484241140a093807,2,0x1000100000000000000000000⟩ :=
  fork (s:=⟨8,0x484241140a093807,2,0x1000100000000000000000000⟩) (includeChild 80 n08317 (includeChild 96 n08319 (noneLeft _))) (by decide +kernel)
theorem n08321 : Solved ⟨9,0x60504241140a093807,1,0x0⟩ :=
  fork (s:=⟨9,0x60504241140a093807,1,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n08320 : Solved ⟨8,0x504241140a093807,2,0x1000000000000000000000000⟩ :=
  fork (s:=⟨8,0x504241140a093807,2,0x1000000000000000000000000⟩) (includeChild 96 n08321 (noneLeft _)) (by decide +kernel)
theorem n08322 : Solved ⟨8,0x604241140a093807,2,0x0⟩ :=
  fork (s:=⟨8,0x604241140a093807,2,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n08308 : Solved ⟨7,0x4241140a093807,3,0x1000101100000000000000000⟩ :=
  fork (s:=⟨7,0x4241140a093807,3,0x1000101100000000000000000⟩) (includeChild 68 n08309 (includeChild 72 n08316 (includeChild 80 n08320 (includeChild 96 n08322 (noneLeft _))))) (by decide +kernel)
theorem n08326 : Solved ⟨10,0x6050484441140a093807,0,0x0⟩ :=
  overfull 6 (by decide +kernel)
theorem n08325 : Solved ⟨9,0x50484441140a093807,1,0x1000000000000000000000000⟩ :=
  fork (s:=⟨9,0x50484441140a093807,1,0x1000000000000000000000000⟩) (includeChild 96 n08326 (noneLeft _)) (by decide +kernel)
theorem n08327 : Solved ⟨9,0x60484441140a093807,1,0x0⟩ :=
  fork (s:=⟨9,0x60484441140a093807,1,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n08324 : Solved ⟨8,0x484441140a093807,2,0x1000100000000000000000000⟩ :=
  fork (s:=⟨8,0x484441140a093807,2,0x1000100000000000000000000⟩) (includeChild 80 n08325 (includeChild 96 n08327 (noneLeft _))) (by decide +kernel)
theorem n08329 : Solved ⟨9,0x60504441140a093807,1,0x0⟩ :=
  fork (s:=⟨9,0x60504441140a093807,1,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n08328 : Solved ⟨8,0x504441140a093807,2,0x1000000000000000000000000⟩ :=
  fork (s:=⟨8,0x504441140a093807,2,0x1000000000000000000000000⟩) (includeChild 96 n08329 (noneLeft _)) (by decide +kernel)
theorem n08330 : Solved ⟨8,0x604441140a093807,2,0x0⟩ :=
  fork (s:=⟨8,0x604441140a093807,2,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n08323 : Solved ⟨7,0x4441140a093807,3,0x1000101000000000000000000⟩ :=
  fork (s:=⟨7,0x4441140a093807,3,0x1000101000000000000000000⟩) (includeChild 72 n08324 (includeChild 80 n08328 (includeChild 96 n08330 (noneLeft _)))) (by decide +kernel)
theorem n08333 : Solved ⟨9,0x60504841140a093807,1,0x0⟩ :=
  fork (s:=⟨9,0x60504841140a093807,1,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n08332 : Solved ⟨8,0x504841140a093807,2,0x1000000000000000000000000⟩ :=
  fork (s:=⟨8,0x504841140a093807,2,0x1000000000000000000000000⟩) (includeChild 96 n08333 (noneLeft _)) (by decide +kernel)
theorem n08334 : Solved ⟨8,0x604841140a093807,2,0x0⟩ :=
  fork (s:=⟨8,0x604841140a093807,2,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n08331 : Solved ⟨7,0x4841140a093807,3,0x1000100000000000000000000⟩ :=
  fork (s:=⟨7,0x4841140a093807,3,0x1000100000000000000000000⟩) (includeChild 80 n08332 (includeChild 96 n08334 (noneLeft _))) (by decide +kernel)
theorem n08336 : Solved ⟨8,0x605041140a093807,2,0x0⟩ :=
  fork (s:=⟨8,0x605041140a093807,2,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n08335 : Solved ⟨7,0x5041140a093807,3,0x1000000000000000000000000⟩ :=
  fork (s:=⟨7,0x5041140a093807,3,0x1000000000000000000000000⟩) (includeChild 96 n08336 (noneLeft _)) (by decide +kernel)
theorem n08337 : Solved ⟨7,0x6041140a093807,3,0x0⟩ :=
  fork (s:=⟨7,0x6041140a093807,3,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n08307 : Solved ⟨6,0x41140a093807,4,0x1000101140000000000000000⟩ :=
  fork (s:=⟨6,0x41140a093807,4,0x1000101140000000000000000⟩) (includeChild 66 n08308 (includeChild 68 n08323 (includeChild 72 n08331 (includeChild 80 n08335 (includeChild 96 n08337 (noneLeft _)))))) (by decide +kernel)
theorem n08338 : Solved ⟨6,0x42140a093807,4,0x1000101100000000000000000⟩ :=
  smaller 0x542310 0x6543201 5 (by decide +kernel)
theorem n08342 : Solved ⟨9,0x60504844140a093807,1,0x0⟩ :=
  fork (s:=⟨9,0x60504844140a093807,1,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n08341 : Solved ⟨8,0x504844140a093807,2,0x1000000000000000000000000⟩ :=
  fork (s:=⟨8,0x504844140a093807,2,0x1000000000000000000000000⟩) (includeChild 96 n08342 (noneLeft _)) (by decide +kernel)
theorem n08343 : Solved ⟨8,0x604844140a093807,2,0x0⟩ :=
  fork (s:=⟨8,0x604844140a093807,2,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n08340 : Solved ⟨7,0x4844140a093807,3,0x1000100000000000000000000⟩ :=
  fork (s:=⟨7,0x4844140a093807,3,0x1000100000000000000000000⟩) (includeChild 80 n08341 (includeChild 96 n08343 (noneLeft _))) (by decide +kernel)
theorem n08345 : Solved ⟨8,0x605044140a093807,2,0x0⟩ :=
  fork (s:=⟨8,0x605044140a093807,2,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n08344 : Solved ⟨7,0x5044140a093807,3,0x1000000000000000000000000⟩ :=
  fork (s:=⟨7,0x5044140a093807,3,0x1000000000000000000000000⟩) (includeChild 96 n08345 (noneLeft _)) (by decide +kernel)
theorem n08346 : Solved ⟨7,0x6044140a093807,3,0x0⟩ :=
  fork (s:=⟨7,0x6044140a093807,3,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n08339 : Solved ⟨6,0x44140a093807,4,0x1000101000000000000000000⟩ :=
  fork (s:=⟨6,0x44140a093807,4,0x1000101000000000000000000⟩) (includeChild 72 n08340 (includeChild 80 n08344 (includeChild 96 n08346 (noneLeft _)))) (by decide +kernel)
theorem n08349 : Solved ⟨8,0x605048140a093807,2,0x0⟩ :=
  fork (s:=⟨8,0x605048140a093807,2,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n08348 : Solved ⟨7,0x5048140a093807,3,0x1000000000000000000000000⟩ :=
  fork (s:=⟨7,0x5048140a093807,3,0x1000000000000000000000000⟩) (includeChild 96 n08349 (noneLeft _)) (by decide +kernel)
theorem n08350 : Solved ⟨7,0x6048140a093807,3,0x0⟩ :=
  fork (s:=⟨7,0x6048140a093807,3,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n08347 : Solved ⟨6,0x48140a093807,4,0x1000100000000000000000000⟩ :=
  fork (s:=⟨6,0x48140a093807,4,0x1000100000000000000000000⟩) (includeChild 80 n08348 (includeChild 96 n08350 (noneLeft _))) (by decide +kernel)
theorem n08352 : Solved ⟨7,0x6050140a093807,3,0x0⟩ :=
  fork (s:=⟨7,0x6050140a093807,3,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n08351 : Solved ⟨6,0x50140a093807,4,0x1000000000000000000000000⟩ :=
  fork (s:=⟨6,0x50140a093807,4,0x1000000000000000000000000⟩) (includeChild 96 n08352 (noneLeft _)) (by decide +kernel)
theorem n08353 : Solved ⟨6,0x60140a093807,4,0x0⟩ :=
  fork (s:=⟨6,0x60140a093807,4,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n08268 : Solved ⟨5,0x140a093807,5,0x1000101160000001600000000⟩ :=
  fork (s:=⟨5,0x140a093807,5,0x1000101160000001600000000⟩) (includeChild 33 n08269 (includeChild 34 n08270 (includeChild 36 n08271 (includeChild 65 n08307 (includeChild 66 n08338 (includeChild 68 n08339 (includeChild 72 n08347 (includeChild 80 n08351 (includeChild 96 n08353 (noneLeft _)))))))))) (by decide +kernel)
theorem n08354 : Solved ⟨5,0x210a093807,5,0x1000101160000001400000000⟩ :=
  smaller 0x43210 0x6453210 4 (by decide +kernel)
theorem n08355 : Solved ⟨5,0x220a093807,5,0x1000101160000001000000000⟩ :=
  smaller 0x43210 0x6453210 4 (by decide +kernel)
theorem n08356 : Solved ⟨5,0x240a093807,5,0x1000101160000000000000000⟩ :=
  smaller 0x43210 0x6453210 4 (by decide +kernel)
theorem n08361 : Solved ⟨9,0x50484442410a093807,1,0x1000000000000000000000000⟩ :=
  overfull 6 (by decide +kernel)
theorem n08362 : Solved ⟨9,0x60484442410a093807,1,0x0⟩ :=
  overfull 6 (by decide +kernel)
theorem n08360 : Solved ⟨8,0x484442410a093807,2,0x1000100000000000000000000⟩ :=
  fork (s:=⟨8,0x484442410a093807,2,0x1000100000000000000000000⟩) (includeChild 80 n08361 (includeChild 96 n08362 (noneLeft _))) (by decide +kernel)
theorem n08364 : Solved ⟨9,0x60504442410a093807,1,0x0⟩ :=
  overfull 6 (by decide +kernel)
theorem n08363 : Solved ⟨8,0x504442410a093807,2,0x1000000000000000000000000⟩ :=
  fork (s:=⟨8,0x504442410a093807,2,0x1000000000000000000000000⟩) (includeChild 96 n08364 (noneLeft _)) (by decide +kernel)
theorem n08365 : Solved ⟨8,0x604442410a093807,2,0x0⟩ :=
  smaller 0x76543210 0x6453210 7 (by decide +kernel)
theorem n08359 : Solved ⟨7,0x4442410a093807,3,0x1000101000000000000000000⟩ :=
  fork (s:=⟨7,0x4442410a093807,3,0x1000101000000000000000000⟩) (includeChild 72 n08360 (includeChild 80 n08363 (includeChild 96 n08365 (noneLeft _)))) (by decide +kernel)
theorem n08368 : Solved ⟨9,0x60504842410a093807,1,0x0⟩ :=
  overfull 6 (by decide +kernel)
theorem n08367 : Solved ⟨8,0x504842410a093807,2,0x1000000000000000000000000⟩ :=
  fork (s:=⟨8,0x504842410a093807,2,0x1000000000000000000000000⟩) (includeChild 96 n08368 (noneLeft _)) (by decide +kernel)
theorem n08369 : Solved ⟨8,0x604842410a093807,2,0x0⟩ :=
  smaller 0x76543210 0x6453210 7 (by decide +kernel)
theorem n08366 : Solved ⟨7,0x4842410a093807,3,0x1000100000000000000000000⟩ :=
  fork (s:=⟨7,0x4842410a093807,3,0x1000100000000000000000000⟩) (includeChild 80 n08367 (includeChild 96 n08369 (noneLeft _))) (by decide +kernel)
theorem n08371 : Solved ⟨8,0x605042410a093807,2,0x0⟩ :=
  fork (s:=⟨8,0x605042410a093807,2,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n08370 : Solved ⟨7,0x5042410a093807,3,0x1000000000000000000000000⟩ :=
  fork (s:=⟨7,0x5042410a093807,3,0x1000000000000000000000000⟩) (includeChild 96 n08371 (noneLeft _)) (by decide +kernel)
theorem n08372 : Solved ⟨7,0x6042410a093807,3,0x0⟩ :=
  smaller 0x6543210 0x6453210 6 (by decide +kernel)
theorem n08358 : Solved ⟨6,0x42410a093807,4,0x1000101100000000000000000⟩ :=
  fork (s:=⟨6,0x42410a093807,4,0x1000101100000000000000000⟩) (includeChild 68 n08359 (includeChild 72 n08366 (includeChild 80 n08370 (includeChild 96 n08372 (noneLeft _))))) (by decide +kernel)
theorem n08376 : Solved ⟨9,0x60504844410a093807,1,0x0⟩ :=
  overfull 6 (by decide +kernel)
theorem n08375 : Solved ⟨8,0x504844410a093807,2,0x1000000000000000000000000⟩ :=
  fork (s:=⟨8,0x504844410a093807,2,0x1000000000000000000000000⟩) (includeChild 96 n08376 (noneLeft _)) (by decide +kernel)
theorem n08377 : Solved ⟨8,0x604844410a093807,2,0x0⟩ :=
  smaller 0x76543210 0x6453210 7 (by decide +kernel)
theorem n08374 : Solved ⟨7,0x4844410a093807,3,0x1000100000000000000000000⟩ :=
  fork (s:=⟨7,0x4844410a093807,3,0x1000100000000000000000000⟩) (includeChild 80 n08375 (includeChild 96 n08377 (noneLeft _))) (by decide +kernel)
theorem n08379 : Solved ⟨8,0x605044410a093807,2,0x0⟩ :=
  fork (s:=⟨8,0x605044410a093807,2,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n08378 : Solved ⟨7,0x5044410a093807,3,0x1000000000000000000000000⟩ :=
  fork (s:=⟨7,0x5044410a093807,3,0x1000000000000000000000000⟩) (includeChild 96 n08379 (noneLeft _)) (by decide +kernel)
theorem n08380 : Solved ⟨7,0x6044410a093807,3,0x0⟩ :=
  smaller 0x6543210 0x6453210 6 (by decide +kernel)
theorem n08373 : Solved ⟨6,0x44410a093807,4,0x1000101000000000000000000⟩ :=
  fork (s:=⟨6,0x44410a093807,4,0x1000101000000000000000000⟩) (includeChild 72 n08374 (includeChild 80 n08378 (includeChild 96 n08380 (noneLeft _)))) (by decide +kernel)
theorem n08383 : Solved ⟨8,0x605048410a093807,2,0x0⟩ :=
  fork (s:=⟨8,0x605048410a093807,2,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n08382 : Solved ⟨7,0x5048410a093807,3,0x1000000000000000000000000⟩ :=
  fork (s:=⟨7,0x5048410a093807,3,0x1000000000000000000000000⟩) (includeChild 96 n08383 (noneLeft _)) (by decide +kernel)
theorem n08384 : Solved ⟨7,0x6048410a093807,3,0x0⟩ :=
  smaller 0x6543210 0x6453210 6 (by decide +kernel)
theorem n08381 : Solved ⟨6,0x48410a093807,4,0x1000100000000000000000000⟩ :=
  fork (s:=⟨6,0x48410a093807,4,0x1000100000000000000000000⟩) (includeChild 80 n08382 (includeChild 96 n08384 (noneLeft _))) (by decide +kernel)
theorem n08386 : Solved ⟨7,0x6050410a093807,3,0x0⟩ :=
  fork (s:=⟨7,0x6050410a093807,3,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n08385 : Solved ⟨6,0x50410a093807,4,0x1000000000000000000000000⟩ :=
  fork (s:=⟨6,0x50410a093807,4,0x1000000000000000000000000⟩) (includeChild 96 n08386 (noneLeft _)) (by decide +kernel)
theorem n08387 : Solved ⟨6,0x60410a093807,4,0x0⟩ :=
  smaller 0x543210 0x6453210 5 (by decide +kernel)
theorem n08357 : Solved ⟨5,0x410a093807,5,0x1000101140000000000000000⟩ :=
  fork (s:=⟨5,0x410a093807,5,0x1000101140000000000000000⟩) (includeChild 66 n08358 (includeChild 68 n08373 (includeChild 72 n08381 (includeChild 80 n08385 (includeChild 96 n08387 (noneLeft _)))))) (by decide +kernel)
theorem n08388 : Solved ⟨5,0x420a093807,5,0x1000101100000000000000000⟩ :=
  smaller 0x42310 0x6543201 4 (by decide +kernel)
theorem n08392 : Solved ⟨8,0x605048440a093807,2,0x0⟩ :=
  fork (s:=⟨8,0x605048440a093807,2,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n08391 : Solved ⟨7,0x5048440a093807,3,0x1000000000000000000000000⟩ :=
  fork (s:=⟨7,0x5048440a093807,3,0x1000000000000000000000000⟩) (includeChild 96 n08392 (noneLeft _)) (by decide +kernel)
theorem n08393 : Solved ⟨7,0x6048440a093807,3,0x0⟩ :=
  smaller 0x6543210 0x6453210 6 (by decide +kernel)
theorem n08390 : Solved ⟨6,0x48440a093807,4,0x1000100000000000000000000⟩ :=
  fork (s:=⟨6,0x48440a093807,4,0x1000100000000000000000000⟩) (includeChild 80 n08391 (includeChild 96 n08393 (noneLeft _))) (by decide +kernel)
theorem n08395 : Solved ⟨7,0x6050440a093807,3,0x0⟩ :=
  fork (s:=⟨7,0x6050440a093807,3,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n08394 : Solved ⟨6,0x50440a093807,4,0x1000000000000000000000000⟩ :=
  fork (s:=⟨6,0x50440a093807,4,0x1000000000000000000000000⟩) (includeChild 96 n08395 (noneLeft _)) (by decide +kernel)
theorem n08396 : Solved ⟨6,0x60440a093807,4,0x0⟩ :=
  smaller 0x543210 0x6453210 5 (by decide +kernel)
theorem n08389 : Solved ⟨5,0x440a093807,5,0x1000101000000000000000000⟩ :=
  fork (s:=⟨5,0x440a093807,5,0x1000101000000000000000000⟩) (includeChild 72 n08390 (includeChild 80 n08394 (includeChild 96 n08396 (noneLeft _)))) (by decide +kernel)
theorem n08399 : Solved ⟨7,0x6050480a093807,3,0x0⟩ :=
  fork (s:=⟨7,0x6050480a093807,3,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n08398 : Solved ⟨6,0x50480a093807,4,0x1000000000000000000000000⟩ :=
  fork (s:=⟨6,0x50480a093807,4,0x1000000000000000000000000⟩) (includeChild 96 n08399 (noneLeft _)) (by decide +kernel)
theorem n08400 : Solved ⟨6,0x60480a093807,4,0x0⟩ :=
  smaller 0x543210 0x6453210 5 (by decide +kernel)
theorem n08397 : Solved ⟨5,0x480a093807,5,0x1000100000000000000000000⟩ :=
  fork (s:=⟨5,0x480a093807,5,0x1000100000000000000000000⟩) (includeChild 80 n08398 (includeChild 96 n08400 (noneLeft _))) (by decide +kernel)
theorem n08402 : Solved ⟨6,0x60500a093807,4,0x0⟩ :=
  fork (s:=⟨6,0x60500a093807,4,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n08401 : Solved ⟨5,0x500a093807,5,0x1000000000000000000000000⟩ :=
  fork (s:=⟨5,0x500a093807,5,0x1000000000000000000000000⟩) (includeChild 96 n08402 (noneLeft _)) (by decide +kernel)
theorem n08403 : Solved ⟨5,0x600a093807,5,0x0⟩ :=
  smaller 0x43210 0x6453210 4 (by decide +kernel)
theorem n08404 : Solved ⟨4,0xc093807,6,0x1000101160000001600160000⟩ :=
  smaller 0x3210 0x6543120 3 (by decide +kernel)
theorem n08405 : Solved ⟨4,0x11093807,6,0x1000101160000001600140000⟩ :=
  smaller 0x3201 0x6210543 3 (by decide +kernel)
end Prism.Frontier
end

section
set_option genInjectivity false
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 16384
namespace Prism.Frontier
theorem n08407 : Solved ⟨5,0x1412093807,5,0x1000101160000001600000000⟩ :=
  smaller 0x24310 0x6534201 3 (by decide +kernel)
theorem n08408 : Solved ⟨5,0x2112093807,5,0x1000101160000001400000000⟩ :=
  smaller 0x34210 0x6453210 3 (by decide +kernel)
theorem n08409 : Solved ⟨5,0x2212093807,5,0x1000101160000001000000000⟩ :=
  smaller 0x42310 0x6534201 4 (by decide +kernel)
theorem n08415 : Solved ⟨10,0x50484442412412093807,0,0x1000000000000000000000000⟩ :=
  overfull 6 (by decide +kernel)
theorem n08416 : Solved ⟨10,0x60484442412412093807,0,0x0⟩ :=
  overfull 6 (by decide +kernel)
theorem n08414 : Solved ⟨9,0x484442412412093807,1,0x1000100000000000000000000⟩ :=
  fork (s:=⟨9,0x484442412412093807,1,0x1000100000000000000000000⟩) (includeChild 80 n08415 (includeChild 96 n08416 (noneLeft _))) (by decide +kernel)
theorem n08417 : Solved ⟨9,0x504442412412093807,1,0x1000000000000000000000000⟩ :=
  smaller 0x875642310 0x6534201 8 (by decide +kernel)
theorem n08418 : Solved ⟨9,0x604442412412093807,1,0x0⟩ :=
  smaller 0x867534210 0x6453120 8 (by decide +kernel)
theorem n08413 : Solved ⟨8,0x4442412412093807,2,0x1000101000000000000000000⟩ :=
  fork (s:=⟨8,0x4442412412093807,2,0x1000101000000000000000000⟩) (includeChild 72 n08414 (includeChild 80 n08417 (includeChild 96 n08418 (noneLeft _)))) (by decide +kernel)
theorem n08421 : Solved ⟨10,0x60504842412412093807,0,0x0⟩ :=
  overfull 6 (by decide +kernel)
theorem n08420 : Solved ⟨9,0x504842412412093807,1,0x1000000000000000000000000⟩ :=
  fork (s:=⟨9,0x504842412412093807,1,0x1000000000000000000000000⟩) (includeChild 96 n08421 (noneLeft _)) (by decide +kernel)
theorem n08422 : Solved ⟨9,0x604842412412093807,1,0x0⟩ :=
  fork (s:=⟨9,0x604842412412093807,1,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n08419 : Solved ⟨8,0x4842412412093807,2,0x1000100000000000000000000⟩ :=
  fork (s:=⟨8,0x4842412412093807,2,0x1000100000000000000000000⟩) (includeChild 80 n08420 (includeChild 96 n08422 (noneLeft _))) (by decide +kernel)
theorem n08423 : Solved ⟨8,0x5042412412093807,2,0x1000000000000000000000000⟩ :=
  smaller 0x75642310 0x6534201 7 (by decide +kernel)
theorem n08424 : Solved ⟨8,0x6042412412093807,2,0x0⟩ :=
  fork (s:=⟨8,0x6042412412093807,2,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n08412 : Solved ⟨7,0x42412412093807,3,0x1000101100000000000000000⟩ :=
  fork (s:=⟨7,0x42412412093807,3,0x1000101100000000000000000⟩) (includeChild 68 n08413 (includeChild 72 n08419 (includeChild 80 n08423 (includeChild 96 n08424 (noneLeft _))))) (by decide +kernel)
theorem n08425 : Solved ⟨7,0x44412412093807,3,0x1000101000000000000000000⟩ :=
  smaller 0x6534210 0x6453120 6 (by decide +kernel)
theorem n08427 : Solved ⟨8,0x5048412412093807,2,0x1000000000000000000000000⟩ :=
  smaller 0x57643201 0x6210543 6 (by decide +kernel)
theorem n08428 : Solved ⟨8,0x6048412412093807,2,0x0⟩ :=
  smaller 0x76534210 0x6453120 7 (by decide +kernel)
theorem n08426 : Solved ⟨7,0x48412412093807,3,0x1000100000000000000000000⟩ :=
  fork (s:=⟨7,0x48412412093807,3,0x1000100000000000000000000⟩) (includeChild 80 n08427 (includeChild 96 n08428 (noneLeft _))) (by decide +kernel)
theorem n08430 : Solved ⟨8,0x6050412412093807,2,0x0⟩ :=
  smaller 0x57642301 0x6201534 6 (by decide +kernel)
theorem n08429 : Solved ⟨7,0x50412412093807,3,0x1000000000000000000000000⟩ :=
  fork (s:=⟨7,0x50412412093807,3,0x1000000000000000000000000⟩) (includeChild 96 n08430 (noneLeft _)) (by decide +kernel)
theorem n08431 : Solved ⟨7,0x60412412093807,3,0x0⟩ :=
  smaller 0x6534210 0x6453120 6 (by decide +kernel)
theorem n08411 : Solved ⟨6,0x412412093807,4,0x1000101140000000000000000⟩ :=
  fork (s:=⟨6,0x412412093807,4,0x1000101140000000000000000⟩) (includeChild 66 n08412 (includeChild 68 n08425 (includeChild 72 n08426 (includeChild 80 n08429 (includeChild 96 n08431 (noneLeft _)))))) (by decide +kernel)
theorem n08432 : Solved ⟨6,0x422412093807,4,0x1000101100000000000000000⟩ :=
  smaller 0x542310 0x6534201 5 (by decide +kernel)
theorem n08433 : Solved ⟨6,0x442412093807,4,0x1000101000000000000000000⟩ :=
  smaller 0x534210 0x6453120 5 (by decide +kernel)
theorem n08434 : Solved ⟨6,0x482412093807,4,0x1000100000000000000000000⟩ :=
  smaller 0x543201 0x6210543 5 (by decide +kernel)
theorem n08435 : Solved ⟨6,0x502412093807,4,0x1000000000000000000000000⟩ :=
  smaller 0x542310 0x6534201 5 (by decide +kernel)
theorem n08436 : Solved ⟨6,0x602412093807,4,0x0⟩ :=
  smaller 0x534210 0x6453120 5 (by decide +kernel)
theorem n08410 : Solved ⟨5,0x2412093807,5,0x1000101160000000000000000⟩ :=
  fork (s:=⟨5,0x2412093807,5,0x1000101160000000000000000⟩) (includeChild 65 n08411 (includeChild 66 n08432 (includeChild 68 n08433 (includeChild 72 n08434 (includeChild 80 n08435 (includeChild 96 n08436 (noneLeft _))))))) (by decide +kernel)
theorem n08441 : Solved ⟨9,0x504844424112093807,1,0x1000000000000000000000000⟩ :=
  overfull 6 (by decide +kernel)
theorem n08442 : Solved ⟨9,0x604844424112093807,1,0x0⟩ :=
  overfull 6 (by decide +kernel)
theorem n08440 : Solved ⟨8,0x4844424112093807,2,0x1000100000000000000000000⟩ :=
  fork (s:=⟨8,0x4844424112093807,2,0x1000100000000000000000000⟩) (includeChild 80 n08441 (includeChild 96 n08442 (noneLeft _))) (by decide +kernel)
theorem n08443 : Solved ⟨8,0x5044424112093807,2,0x1000000000000000000000000⟩ :=
  smaller 0x76452310 0x6534201 7 (by decide +kernel)
theorem n08444 : Solved ⟨8,0x6044424112093807,2,0x0⟩ :=
  fork (s:=⟨8,0x6044424112093807,2,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n08439 : Solved ⟨7,0x44424112093807,3,0x1000101000000000000000000⟩ :=
  fork (s:=⟨7,0x44424112093807,3,0x1000101000000000000000000⟩) (includeChild 72 n08440 (includeChild 80 n08443 (includeChild 96 n08444 (noneLeft _)))) (by decide +kernel)
theorem n08447 : Solved ⟨9,0x605048424112093807,1,0x0⟩ :=
  overfull 6 (by decide +kernel)
theorem n08446 : Solved ⟨8,0x5048424112093807,2,0x1000000000000000000000000⟩ :=
  fork (s:=⟨8,0x5048424112093807,2,0x1000000000000000000000000⟩) (includeChild 96 n08447 (noneLeft _)) (by decide +kernel)
theorem n08448 : Solved ⟨8,0x6048424112093807,2,0x0⟩ :=
  fork (s:=⟨8,0x6048424112093807,2,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n08445 : Solved ⟨7,0x48424112093807,3,0x1000100000000000000000000⟩ :=
  fork (s:=⟨7,0x48424112093807,3,0x1000100000000000000000000⟩) (includeChild 80 n08446 (includeChild 96 n08448 (noneLeft _))) (by decide +kernel)
theorem n08449 : Solved ⟨7,0x50424112093807,3,0x1000000000000000000000000⟩ :=
  smaller 0x6452310 0x6534201 6 (by decide +kernel)
theorem n08450 : Solved ⟨7,0x60424112093807,3,0x0⟩ :=
  fork (s:=⟨7,0x60424112093807,3,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n08438 : Solved ⟨6,0x424112093807,4,0x1000101100000000000000000⟩ :=
  fork (s:=⟨6,0x424112093807,4,0x1000101100000000000000000⟩) (includeChild 68 n08439 (includeChild 72 n08445 (includeChild 80 n08449 (includeChild 96 n08450 (noneLeft _))))) (by decide +kernel)
theorem n08453 : Solved ⟨8,0x5048444112093807,2,0x1000000000000000000000000⟩ :=
  smaller 0x54763201 0x6210543 5 (by decide +kernel)
theorem n08454 : Solved ⟨8,0x6048444112093807,2,0x0⟩ :=
  fork (s:=⟨8,0x6048444112093807,2,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n08452 : Solved ⟨7,0x48444112093807,3,0x1000100000000000000000000⟩ :=
  fork (s:=⟨7,0x48444112093807,3,0x1000100000000000000000000⟩) (includeChild 80 n08453 (includeChild 96 n08454 (noneLeft _))) (by decide +kernel)
theorem n08456 : Solved ⟨8,0x6050444112093807,2,0x0⟩ :=
  fork (s:=⟨8,0x6050444112093807,2,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n08455 : Solved ⟨7,0x50444112093807,3,0x1000000000000000000000000⟩ :=
  fork (s:=⟨7,0x50444112093807,3,0x1000000000000000000000000⟩) (includeChild 96 n08456 (noneLeft _)) (by decide +kernel)
theorem n08457 : Solved ⟨7,0x60444112093807,3,0x0⟩ :=
  fork (s:=⟨7,0x60444112093807,3,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n08451 : Solved ⟨6,0x444112093807,4,0x1000101000000000000000000⟩ :=
  fork (s:=⟨6,0x444112093807,4,0x1000101000000000000000000⟩) (includeChild 72 n08452 (includeChild 80 n08455 (includeChild 96 n08457 (noneLeft _)))) (by decide +kernel)
theorem n08459 : Solved ⟨7,0x50484112093807,3,0x1000000000000000000000000⟩ :=
  smaller 0x4653201 0x6210543 5 (by decide +kernel)
theorem n08460 : Solved ⟨7,0x60484112093807,3,0x0⟩ :=
  smaller 0x4653201 0x6210543 5 (by decide +kernel)
theorem n08458 : Solved ⟨6,0x484112093807,4,0x1000100000000000000000000⟩ :=
  fork (s:=⟨6,0x484112093807,4,0x1000100000000000000000000⟩) (includeChild 80 n08459 (includeChild 96 n08460 (noneLeft _))) (by decide +kernel)
theorem n08462 : Solved ⟨7,0x60504112093807,3,0x0⟩ :=
  smaller 0x4652301 0x6201534 5 (by decide +kernel)
theorem n08461 : Solved ⟨6,0x504112093807,4,0x1000000000000000000000000⟩ :=
  fork (s:=⟨6,0x504112093807,4,0x1000000000000000000000000⟩) (includeChild 96 n08462 (noneLeft _)) (by decide +kernel)
theorem n08463 : Solved ⟨6,0x604112093807,4,0x0⟩ :=
  fork (s:=⟨6,0x604112093807,4,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n08437 : Solved ⟨5,0x4112093807,5,0x1000101140000000000000000⟩ :=
  fork (s:=⟨5,0x4112093807,5,0x1000101140000000000000000⟩) (includeChild 66 n08438 (includeChild 68 n08451 (includeChild 72 n08458 (includeChild 80 n08461 (includeChild 96 n08463 (noneLeft _)))))) (by decide +kernel)
theorem n08464 : Solved ⟨5,0x4212093807,5,0x1000101100000000000000000⟩ :=
  smaller 0x42310 0x6534201 4 (by decide +kernel)
theorem n08466 : Solved ⟨6,0x484412093807,4,0x1000100000000000000000000⟩ :=
  smaller 0x453201 0x6210543 4 (by decide +kernel)
theorem n08467 : Solved ⟨6,0x504412093807,4,0x1000000000000000000000000⟩ :=
  smaller 0x542310 0x6534201 5 (by decide +kernel)
theorem n08468 : Solved ⟨6,0x604412093807,4,0x0⟩ :=
  fork (s:=⟨6,0x604412093807,4,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n08465 : Solved ⟨5,0x4412093807,5,0x1000101000000000000000000⟩ :=
  fork (s:=⟨5,0x4412093807,5,0x1000101000000000000000000⟩) (includeChild 72 n08466 (includeChild 80 n08467 (includeChild 96 n08468 (noneLeft _)))) (by decide +kernel)
theorem n08469 : Solved ⟨5,0x4812093807,5,0x1000100000000000000000000⟩ :=
  smaller 0x43201 0x6210543 4 (by decide +kernel)
theorem n08470 : Solved ⟨5,0x5012093807,5,0x1000000000000000000000000⟩ :=
  smaller 0x42310 0x6534201 4 (by decide +kernel)
theorem n08471 : Solved ⟨5,0x6012093807,5,0x0⟩ :=
  smaller 0x43201 0x6210543 4 (by decide +kernel)
theorem n08406 : Solved ⟨4,0x12093807,6,0x1000101160000001600100000⟩ :=
  fork (s:=⟨4,0x12093807,6,0x1000101160000001600100000⟩) (includeChild 20 n08407 (includeChild 33 n08408 (includeChild 34 n08409 (includeChild 36 n08410 (includeChild 65 n08437 (includeChild 66 n08464 (includeChild 68 n08465 (includeChild 72 n08469 (includeChild 80 n08470 (includeChild 96 n08471 (noneLeft _))))))))))) (by decide +kernel)
theorem n08472 : Solved ⟨4,0x14093807,6,0x1000101160000001600000000⟩ :=
  smaller 0x3210 0x6543120 3 (by decide +kernel)
theorem n08473 : Solved ⟨4,0x21093807,6,0x1000101160000001400000000⟩ :=
  smaller 0x3210 0x6453210 3 (by decide +kernel)
theorem n08474 : Solved ⟨4,0x22093807,6,0x1000101160000001000000000⟩ :=
  smaller 0x3210 0x6453210 3 (by decide +kernel)
theorem n08475 : Solved ⟨4,0x24093807,6,0x1000101160000000000000000⟩ :=
  smaller 0x3210 0x6453210 3 (by decide +kernel)
theorem n08480 : Solved ⟨8,0x5048444241093807,2,0x1000000000000000000000000⟩ :=
  overfull 6 (by decide +kernel)
theorem n08481 : Solved ⟨8,0x6048444241093807,2,0x0⟩ :=
  overfull 6 (by decide +kernel)
theorem n08479 : Solved ⟨7,0x48444241093807,3,0x1000100000000000000000000⟩ :=
  fork (s:=⟨7,0x48444241093807,3,0x1000100000000000000000000⟩) (includeChild 80 n08480 (includeChild 96 n08481 (noneLeft _))) (by decide +kernel)
theorem n08483 : Solved ⟨8,0x6050444241093807,2,0x0⟩ :=
  overfull 6 (by decide +kernel)
theorem n08482 : Solved ⟨7,0x50444241093807,3,0x1000000000000000000000000⟩ :=
  fork (s:=⟨7,0x50444241093807,3,0x1000000000000000000000000⟩) (includeChild 96 n08483 (noneLeft _)) (by decide +kernel)
theorem n08484 : Solved ⟨7,0x60444241093807,3,0x0⟩ :=
  smaller 0x6543210 0x6453210 6 (by decide +kernel)
theorem n08478 : Solved ⟨6,0x444241093807,4,0x1000101000000000000000000⟩ :=
  fork (s:=⟨6,0x444241093807,4,0x1000101000000000000000000⟩) (includeChild 72 n08479 (includeChild 80 n08482 (includeChild 96 n08484 (noneLeft _)))) (by decide +kernel)
theorem n08487 : Solved ⟨8,0x6050484241093807,2,0x0⟩ :=
  overfull 6 (by decide +kernel)
theorem n08486 : Solved ⟨7,0x50484241093807,3,0x1000000000000000000000000⟩ :=
  fork (s:=⟨7,0x50484241093807,3,0x1000000000000000000000000⟩) (includeChild 96 n08487 (noneLeft _)) (by decide +kernel)
theorem n08488 : Solved ⟨7,0x60484241093807,3,0x0⟩ :=
  smaller 0x6543210 0x6453210 6 (by decide +kernel)
theorem n08485 : Solved ⟨6,0x484241093807,4,0x1000100000000000000000000⟩ :=
  fork (s:=⟨6,0x484241093807,4,0x1000100000000000000000000⟩) (includeChild 80 n08486 (includeChild 96 n08488 (noneLeft _))) (by decide +kernel)
theorem n08490 : Solved ⟨7,0x60504241093807,3,0x0⟩ :=
  fork (s:=⟨7,0x60504241093807,3,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n08489 : Solved ⟨6,0x504241093807,4,0x1000000000000000000000000⟩ :=
  fork (s:=⟨6,0x504241093807,4,0x1000000000000000000000000⟩) (includeChild 96 n08490 (noneLeft _)) (by decide +kernel)
theorem n08491 : Solved ⟨6,0x604241093807,4,0x0⟩ :=
  smaller 0x543210 0x6453210 5 (by decide +kernel)
theorem n08477 : Solved ⟨5,0x4241093807,5,0x1000101100000000000000000⟩ :=
  fork (s:=⟨5,0x4241093807,5,0x1000101100000000000000000⟩) (includeChild 68 n08478 (includeChild 72 n08485 (includeChild 80 n08489 (includeChild 96 n08491 (noneLeft _))))) (by decide +kernel)
theorem n08492 : Solved ⟨5,0x4441093807,5,0x1000101000000000000000000⟩ :=
  smaller 0x43210 0x6543120 4 (by decide +kernel)
theorem n08494 : Solved ⟨6,0x504841093807,4,0x1000000000000000000000000⟩ :=
  smaller 0x354201 0x6210543 4 (by decide +kernel)
theorem n08495 : Solved ⟨6,0x604841093807,4,0x0⟩ :=
  smaller 0x543210 0x6453210 5 (by decide +kernel)
theorem n08493 : Solved ⟨5,0x4841093807,5,0x1000100000000000000000000⟩ :=
  fork (s:=⟨5,0x4841093807,5,0x1000100000000000000000000⟩) (includeChild 80 n08494 (includeChild 96 n08495 (noneLeft _))) (by decide +kernel)
theorem n08497 : Solved ⟨6,0x605041093807,4,0x0⟩ :=
  fork (s:=⟨6,0x605041093807,4,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n08496 : Solved ⟨5,0x5041093807,5,0x1000000000000000000000000⟩ :=
  fork (s:=⟨5,0x5041093807,5,0x1000000000000000000000000⟩) (includeChild 96 n08497 (noneLeft _)) (by decide +kernel)
theorem n08498 : Solved ⟨5,0x6041093807,5,0x0⟩ :=
  smaller 0x43210 0x6453210 4 (by decide +kernel)
theorem n08476 : Solved ⟨4,0x41093807,6,0x1000101140000000000000000⟩ :=
  fork (s:=⟨4,0x41093807,6,0x1000101140000000000000000⟩) (includeChild 66 n08477 (includeChild 68 n08492 (includeChild 72 n08493 (includeChild 80 n08496 (includeChild 96 n08498 (noneLeft _)))))) (by decide +kernel)
theorem n08501 : Solved ⟨6,0x484442093807,4,0x1000100000000000000000000⟩ :=
  smaller 0x435201 0x6210543 3 (by decide +kernel)
theorem n08503 : Solved ⟨7,0x60504442093807,3,0x0⟩ :=
  fork (s:=⟨7,0x60504442093807,3,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n08502 : Solved ⟨6,0x504442093807,4,0x1000000000000000000000000⟩ :=
  fork (s:=⟨6,0x504442093807,4,0x1000000000000000000000000⟩) (includeChild 96 n08503 (noneLeft _)) (by decide +kernel)
theorem n08504 : Solved ⟨6,0x604442093807,4,0x0⟩ :=
  smaller 0x543210 0x6453210 5 (by decide +kernel)
theorem n08500 : Solved ⟨5,0x4442093807,5,0x1000101000000000000000000⟩ :=
  fork (s:=⟨5,0x4442093807,5,0x1000101000000000000000000⟩) (includeChild 72 n08501 (includeChild 80 n08502 (includeChild 96 n08504 (noneLeft _)))) (by decide +kernel)
theorem n08505 : Solved ⟨5,0x4842093807,5,0x1000100000000000000000000⟩ :=
  smaller 0x34201 0x6210543 3 (by decide +kernel)
theorem n08507 : Solved ⟨6,0x605042093807,4,0x0⟩ :=
  smaller 0x354201 0x6210543 4 (by decide +kernel)
theorem n08506 : Solved ⟨5,0x5042093807,5,0x1000000000000000000000000⟩ :=
  fork (s:=⟨5,0x5042093807,5,0x1000000000000000000000000⟩) (includeChild 96 n08507 (noneLeft _)) (by decide +kernel)
theorem n08508 : Solved ⟨5,0x6042093807,5,0x0⟩ :=
  smaller 0x43210 0x6453210 4 (by decide +kernel)
theorem n08499 : Solved ⟨4,0x42093807,6,0x1000101100000000000000000⟩ :=
  fork (s:=⟨4,0x42093807,6,0x1000101100000000000000000⟩) (includeChild 68 n08500 (includeChild 72 n08505 (includeChild 80 n08506 (includeChild 96 n08508 (noneLeft _))))) (by decide +kernel)
theorem n08509 : Solved ⟨4,0x44093807,6,0x1000101000000000000000000⟩ :=
  smaller 0x3210 0x6543120 3 (by decide +kernel)
theorem n08510 : Solved ⟨4,0x48093807,6,0x1000100000000000000000000⟩ :=
  smaller 0x3201 0x6210543 3 (by decide +kernel)
theorem n08511 : Solved ⟨4,0x50093807,6,0x1000000000000000000000000⟩ :=
  smaller 0x3201 0x6210543 3 (by decide +kernel)
theorem n08512 : Solved ⟨4,0x60093807,6,0x0⟩ :=
  smaller 0x3210 0x6453210 3 (by decide +kernel)
theorem n08513 : Solved ⟨3,0xa3807,7,0x1000101160000001600161000⟩ :=
  smaller 0x210 0x6543201 2 (by decide +kernel)
theorem n08514 : Solved ⟨3,0xc3807,7,0x1000101160000001600160000⟩ :=
  smaller 0x210 0x6543120 2 (by decide +kernel)
theorem n08515 : Solved ⟨3,0x113807,7,0x1000101160000001600140000⟩ :=
  smaller 0x210 0x6534210 2 (by decide +kernel)
theorem n08516 : Solved ⟨3,0x123807,7,0x1000101160000001600100000⟩ :=
  smaller 0x210 0x6534210 2 (by decide +kernel)
theorem n08517 : Solved ⟨3,0x143807,7,0x1000101160000001600000000⟩ :=
  smaller 0x210 0x6534210 2 (by decide +kernel)
theorem n08518 : Solved ⟨3,0x213807,7,0x1000101160000001400000000⟩ :=
  smaller 0x210 0x6453210 2 (by decide +kernel)
theorem n08519 : Solved ⟨3,0x223807,7,0x1000101160000001000000000⟩ :=
  smaller 0x210 0x6453210 2 (by decide +kernel)
theorem n08520 : Solved ⟨3,0x243807,7,0x1000101160000000000000000⟩ :=
  smaller 0x210 0x6453210 2 (by decide +kernel)
theorem n08525 : Solved ⟨7,0x50484442413807,3,0x1000000000000000000000000⟩ :=
  overfull 6 (by decide +kernel)
theorem n08526 : Solved ⟨7,0x60484442413807,3,0x0⟩ :=
  overfull 6 (by decide +kernel)
theorem n08524 : Solved ⟨6,0x484442413807,4,0x1000100000000000000000000⟩ :=
  fork (s:=⟨6,0x484442413807,4,0x1000100000000000000000000⟩) (includeChild 80 n08525 (includeChild 96 n08526 (noneLeft _))) (by decide +kernel)
theorem n08527 : Solved ⟨6,0x504442413807,4,0x1000000000000000000000000⟩ :=
  smaller 0x543210 0x6534210 5 (by decide +kernel)
theorem n08528 : Solved ⟨6,0x604442413807,4,0x0⟩ :=
  smaller 0x543210 0x6453210 5 (by decide +kernel)
theorem n08523 : Solved ⟨5,0x4442413807,5,0x1000101000000000000000000⟩ :=
  fork (s:=⟨5,0x4442413807,5,0x1000101000000000000000000⟩) (includeChild 72 n08524 (includeChild 80 n08527 (includeChild 96 n08528 (noneLeft _)))) (by decide +kernel)
theorem n08531 : Solved ⟨7,0x60504842413807,3,0x0⟩ :=
  overfull 6 (by decide +kernel)
theorem n08530 : Solved ⟨6,0x504842413807,4,0x1000000000000000000000000⟩ :=
  fork (s:=⟨6,0x504842413807,4,0x1000000000000000000000000⟩) (includeChild 96 n08531 (noneLeft _)) (by decide +kernel)
theorem n08532 : Solved ⟨6,0x604842413807,4,0x0⟩ :=
  smaller 0x543210 0x6453210 5 (by decide +kernel)
theorem n08529 : Solved ⟨5,0x4842413807,5,0x1000100000000000000000000⟩ :=
  fork (s:=⟨5,0x4842413807,5,0x1000100000000000000000000⟩) (includeChild 80 n08530 (includeChild 96 n08532 (noneLeft _))) (by decide +kernel)
theorem n08533 : Solved ⟨5,0x5042413807,5,0x1000000000000000000000000⟩ :=
  smaller 0x43210 0x6534210 4 (by decide +kernel)
theorem n08534 : Solved ⟨5,0x6042413807,5,0x0⟩ :=
  smaller 0x43210 0x6453210 4 (by decide +kernel)
theorem n08522 : Solved ⟨4,0x42413807,6,0x1000101100000000000000000⟩ :=
  fork (s:=⟨4,0x42413807,6,0x1000101100000000000000000⟩) (includeChild 68 n08523 (includeChild 72 n08529 (includeChild 80 n08533 (includeChild 96 n08534 (noneLeft _))))) (by decide +kernel)
theorem n08535 : Solved ⟨4,0x44413807,6,0x1000101000000000000000000⟩ :=
  smaller 0x3210 0x6543120 3 (by decide +kernel)
theorem n08537 : Solved ⟨5,0x5048413807,5,0x1000000000000000000000000⟩ :=
  smaller 0x24301 0x6210543 3 (by decide +kernel)
theorem n08538 : Solved ⟨5,0x6048413807,5,0x0⟩ :=
  smaller 0x43210 0x6453210 4 (by decide +kernel)
theorem n08536 : Solved ⟨4,0x48413807,6,0x1000100000000000000000000⟩ :=
  fork (s:=⟨4,0x48413807,6,0x1000100000000000000000000⟩) (includeChild 80 n08537 (includeChild 96 n08538 (noneLeft _))) (by decide +kernel)
theorem n08539 : Solved ⟨4,0x50413807,6,0x1000000000000000000000000⟩ :=
  smaller 0x3210 0x6534210 3 (by decide +kernel)
theorem n08540 : Solved ⟨4,0x60413807,6,0x0⟩ :=
  smaller 0x3210 0x6453210 3 (by decide +kernel)
theorem n08521 : Solved ⟨3,0x413807,7,0x1000101140000000000000000⟩ :=
  fork (s:=⟨3,0x413807,7,0x1000101140000000000000000⟩) (includeChild 66 n08522 (includeChild 68 n08535 (includeChild 72 n08536 (includeChild 80 n08539 (includeChild 96 n08540 (noneLeft _)))))) (by decide +kernel)
theorem n08541 : Solved ⟨3,0x423807,7,0x1000101100000000000000000⟩ :=
  smaller 0x210 0x6543201 2 (by decide +kernel)
theorem n08542 : Solved ⟨3,0x443807,7,0x1000101000000000000000000⟩ :=
  smaller 0x210 0x6543120 2 (by decide +kernel)
theorem n08543 : Solved ⟨3,0x483807,7,0x1000100000000000000000000⟩ :=
  smaller 0x201 0x6210543 2 (by decide +kernel)
theorem n08544 : Solved ⟨3,0x493807,6,0x15001500140000001600161400⟩ :=
  smaller 0x120 0x5643210 1 (by decide +kernel)
theorem n08545 : Solved ⟨3,0x4a3807,6,0x13001300120000001600161200⟩ :=
  smaller 0x120 0x5643210 1 (by decide +kernel)
theorem n08546 : Solved ⟨3,0x4c3807,6,0x7000700060000001600160600⟩ :=
  smaller 0x120 0x5643210 1 (by decide +kernel)
theorem n08547 : Solved ⟨3,0x503807,7,0x1000000000000000000000000⟩ :=
  smaller 0x210 0x6534210 2 (by decide +kernel)
theorem n08548 : Solved ⟨3,0x513807,6,0x15000001140000001600141600⟩ :=
  smaller 0x120 0x5643210 1 (by decide +kernel)
theorem n08549 : Solved ⟨3,0x523807,6,0x13000001120000001600121600⟩ :=
  smaller 0x120 0x5643210 1 (by decide +kernel)
theorem n08550 : Solved ⟨3,0x543807,6,0x7000001060000001600061600⟩ :=
  smaller 0x120 0x5643210 1 (by decide +kernel)
theorem n08551 : Solved ⟨3,0x603807,7,0x0⟩ :=
  smaller 0x210 0x6453210 2 (by decide +kernel)
theorem n08552 : Solved ⟨3,0x613807,6,0x101140000001400161600⟩ :=
  smaller 0x210 0x6453210 2 (by decide +kernel)
theorem n08553 : Solved ⟨3,0x623807,6,0x101120000001200161600⟩ :=
  smaller 0x210 0x6453210 2 (by decide +kernel)
theorem n08554 : Solved ⟨3,0x643807,6,0x101060000000600161600⟩ :=
  smaller 0x210 0x6453210 2 (by decide +kernel)
theorem n08555 : Solved ⟨2,0x4107,9,0x1000101140000000000000000⟩ :=
  smaller 0x10 0x5643210 1 (by decide +kernel)
theorem n08556 : Solved ⟨2,0x4207,9,0x1000101100000000000000000⟩ :=
  smaller 0x10 0x5643210 1 (by decide +kernel)
theorem n08557 : Solved ⟨2,0x4407,9,0x1000101000000000000000000⟩ :=
  smaller 0x10 0x5643210 1 (by decide +kernel)
theorem n08558 : Solved ⟨2,0x4807,9,0x1000100000000000000000000⟩ :=
  smaller 0x10 0x5643210 1 (by decide +kernel)
theorem n08559 : Solved ⟨2,0x4907,8,0x10015001500140001011601161400⟩ :=
  smaller 0x10 0x5643210 1 (by decide +kernel)
theorem n08560 : Solved ⟨2,0x4a07,8,0x10013001300120001011601161200⟩ :=
  smaller 0x10 0x5643210 1 (by decide +kernel)
theorem n08561 : Solved ⟨2,0x4c07,8,0x10007000700060001011601160600⟩ :=
  smaller 0x10 0x5643210 1 (by decide +kernel)
theorem n08562 : Solved ⟨2,0x5007,9,0x1000000000000000000000000⟩ :=
  smaller 0x10 0x5643210 1 (by decide +kernel)
theorem n08563 : Solved ⟨2,0x5107,8,0x115000001140001011601141600⟩ :=
  smaller 0x10 0x5643210 1 (by decide +kernel)
theorem n08564 : Solved ⟨2,0x5207,8,0x113000001120001011601121600⟩ :=
  smaller 0x10 0x5643210 1 (by decide +kernel)
theorem n08565 : Solved ⟨2,0x5407,8,0x107000001060001011601061600⟩ :=
  smaller 0x10 0x5643210 1 (by decide +kernel)
theorem n08566 : Solved ⟨2,0x5807,8,0x17000000160001011600161600⟩ :=
  smaller 0x10 0x5643210 1 (by decide +kernel)
theorem n08567 : Solved ⟨2,0x6007,9,0x0⟩ :=
  smaller 0x10 0x6453210 1 (by decide +kernel)
theorem n08568 : Solved ⟨2,0x6107,8,0x101140001011401161600⟩ :=
  smaller 0x10 0x6453210 1 (by decide +kernel)
theorem n08569 : Solved ⟨2,0x6207,8,0x101120001011201161600⟩ :=
  smaller 0x10 0x6453210 1 (by decide +kernel)
theorem n08570 : Solved ⟨2,0x6407,8,0x101060001010601161600⟩ :=
  smaller 0x10 0x6453210 1 (by decide +kernel)
theorem n08571 : Solved ⟨2,0x6807,8,0x100160001001601161600⟩ :=
  smaller 0x10 0x6453210 1 (by decide +kernel)
theorem n08572 : Solved ⟨2,0x7007,8,0x1160000011601161600⟩ :=
  smaller 0x10 0x6534210 1 (by decide +kernel)
theorem n08573 : Solved ⟨1,0x9,11,0x1000101160001011601161400⟩ :=
  smaller 0x0 0x6542310 0 (by decide +kernel)
theorem n08574 : Solved ⟨1,0xa,11,0x1000101160001011601161000⟩ :=
  smaller 0x0 0x6542310 0 (by decide +kernel)
theorem n08575 : Solved ⟨1,0xb,10,0x10117011711760117117611761060⟩ :=
  smaller 0x0 0x6542310 0 (by decide +kernel)
theorem n08576 : Solved ⟨1,0xc,11,0x1000101160001011601160000⟩ :=
  smaller 0x0 0x6543120 0 (by decide +kernel)
theorem n08577 : Solved ⟨1,0xd,10,0x101170117055e0117055e055e0448⟩ :=
  smaller 0x0 0x6543120 0 (by decide +kernel)
theorem n08578 : Solved ⟨1,0xe,10,0x101170117033e0117033e033e0228⟩ :=
  smaller 0x0 0x6543201 0 (by decide +kernel)
theorem n08588 : Solved ⟨10,0x3028242221181412110f,0,0x1000101160000000000000000⟩ :=
  overfull 4 (by decide +kernel)
theorem n08589 : Solved ⟨10,0x4128242221181412110f,0,0x1000101140000000000000000⟩ :=
  identify 45 0xfedcba9483726150 0x6321450 (by decide +kernel)
theorem n08590 : Solved ⟨10,0x4228242221181412110f,0,0x1000101100000000000000000⟩ :=
  smaller 0x9875643120 0x6543201 9 (by decide +kernel)
theorem n08591 : Solved ⟨10,0x4428242221181412110f,0,0x1000101000000000000000000⟩ :=
  smaller 0x9867542310 0x6543120 9 (by decide +kernel)
theorem n08592 : Solved ⟨10,0x4828242221181412110f,0,0x1000100000000000000000000⟩ :=
  smaller 0x9786534210 0x6542310 9 (by decide +kernel)
theorem n08593 : Solved ⟨10,0x5028242221181412110f,0,0x1000000000000000000000000⟩ :=
  overfull 4 (by decide +kernel)
theorem n08594 : Solved ⟨10,0x6028242221181412110f,0,0x0⟩ :=
  overfull 5 (by decide +kernel)
theorem n08587 : Solved ⟨9,0x28242221181412110f,1,0x1000101160001000000000000⟩ :=
  fork (s:=⟨9,0x28242221181412110f,1,0x1000101160001000000000000⟩) (includeChild 48 n08588 (includeChild 65 n08589 (includeChild 66 n08590 (includeChild 68 n08591 (includeChild 72 n08592 (includeChild 80 n08593 (includeChild 96 n08594 (noneLeft _)))))))) (by decide +kernel)
theorem n08595 : Solved ⟨9,0x30242221181412110f,1,0x1000101160000000000000000⟩ :=
  overfull 4 (by decide +kernel)
theorem n08597 : Solved ⟨10,0x4241242221181412110f,0,0x1000101100000000000000000⟩ :=
  identify 130 0xfecbda9847653210 0x6352410 (by decide +kernel)
theorem n08598 : Solved ⟨10,0x4441242221181412110f,0,0x1000101000000000000000000⟩ :=
  smaller 0x9867542310 0x6543120 9 (by decide +kernel)
theorem n08599 : Solved ⟨10,0x4841242221181412110f,0,0x1000100000000000000000000⟩ :=
  identify 245 0xfedbac9876532410 0x6521340 (by decide +kernel)
theorem n08600 : Solved ⟨10,0x5041242221181412110f,0,0x1000000000000000000000000⟩ :=
  overfull 4 (by decide +kernel)
theorem n08601 : Solved ⟨10,0x6041242221181412110f,0,0x0⟩ :=
  identify 187 0xfedcba9843726150 0x6321450 (by decide +kernel)
theorem n08596 : Solved ⟨9,0x41242221181412110f,1,0x1000101140000000000000000⟩ :=
  fork (s:=⟨9,0x41242221181412110f,1,0x1000101140000000000000000⟩) (includeChild 66 n08597 (includeChild 68 n08598 (includeChild 72 n08599 (includeChild 80 n08600 (includeChild 96 n08601 (noneLeft _)))))) (by decide +kernel)
theorem n08602 : Solved ⟨9,0x42242221181412110f,1,0x1000101100000000000000000⟩ :=
  smaller 0x875643120 0x6543201 8 (by decide +kernel)
theorem n08603 : Solved ⟨9,0x44242221181412110f,1,0x1000101000000000000000000⟩ :=
  smaller 0x867542310 0x6543120 8 (by decide +kernel)
theorem n08605 : Solved ⟨10,0x5048242221181412110f,0,0x1000000000000000000000000⟩ :=
  overfull 4 (by decide +kernel)
theorem n08606 : Solved ⟨10,0x6048242221181412110f,0,0x0⟩ :=
  identify 267 0xfecbad8937261540 0x6210345 (by decide +kernel)
theorem n08604 : Solved ⟨9,0x48242221181412110f,1,0x1000100000000000000000000⟩ :=
  fork (s:=⟨9,0x48242221181412110f,1,0x1000100000000000000000000⟩) (includeChild 80 n08605 (includeChild 96 n08606 (noneLeft _))) (by decide +kernel)
theorem n08607 : Solved ⟨9,0x50242221181412110f,1,0x1000000000000000000000000⟩ :=
  overfull 4 (by decide +kernel)
theorem n08608 : Solved ⟨9,0x60242221181412110f,1,0x0⟩ :=
  fork (s:=⟨9,0x60242221181412110f,1,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n08586 : Solved ⟨8,0x242221181412110f,2,0x1000101160001010000000000⟩ :=
  fork (s:=⟨8,0x242221181412110f,2,0x1000101160001010000000000⟩) (includeChild 40 n08587 (includeChild 48 n08595 (includeChild 65 n08596 (includeChild 66 n08602 (includeChild 68 n08603 (includeChild 72 n08604 (includeChild 80 n08607 (includeChild 96 n08608 (noneLeft _))))))))) (by decide +kernel)
theorem n08609 : Solved ⟨8,0x282221181412110f,2,0x1000101160001000000000000⟩ :=
  smaller 0x76534210 0x6542310 7 (by decide +kernel)
theorem n08610 : Solved ⟨8,0x302221181412110f,2,0x1000101160000000000000000⟩ :=
  overfull 4 (by decide +kernel)
theorem n08613 : Solved ⟨10,0x4442412221181412110f,0,0x1000101000000000000000000⟩ :=
  smaller 0x6598743210 0x5643210 7 (by decide +kernel)
theorem n08614 : Solved ⟨10,0x4842412221181412110f,0,0x1000100000000000000000000⟩ :=
  smaller 0x6598743210 0x5643210 7 (by decide +kernel)
theorem n08615 : Solved ⟨10,0x5042412221181412110f,0,0x1000000000000000000000000⟩ :=
  overfull 4 (by decide +kernel)
theorem n08616 : Solved ⟨10,0x6042412221181412110f,0,0x0⟩ :=
  identify 1053 0xdcbaef4396587210 0x3256410 (by decide +kernel)
theorem n08612 : Solved ⟨9,0x42412221181412110f,1,0x1000101100000000000000000⟩ :=
  fork (s:=⟨9,0x42412221181412110f,1,0x1000101100000000000000000⟩) (includeChild 68 n08613 (includeChild 72 n08614 (includeChild 80 n08615 (includeChild 96 n08616 (noneLeft _))))) (by decide +kernel)
theorem n08618 : Solved ⟨10,0x4844412221181412110f,0,0x1000100000000000000000000⟩ :=
  smaller 0x6598742310 0x5643120 7 (by decide +kernel)
theorem n08619 : Solved ⟨10,0x5044412221181412110f,0,0x1000000000000000000000000⟩ :=
  overfull 4 (by decide +kernel)
theorem n08620 : Solved ⟨10,0x6044412221181412110f,0,0x0⟩ :=
  identify 849 0xdcefba4965873210 0x3562140 (by decide +kernel)
theorem n08617 : Solved ⟨9,0x44412221181412110f,1,0x1000101000000000000000000⟩ :=
  fork (s:=⟨9,0x44412221181412110f,1,0x1000101000000000000000000⟩) (includeChild 72 n08618 (includeChild 80 n08619 (includeChild 96 n08620 (noneLeft _)))) (by decide +kernel)
theorem n08621 : Solved ⟨9,0x48412221181412110f,1,0x1000100000000000000000000⟩ :=
  smaller 0x876534210 0x6542310 8 (by decide +kernel)
theorem n08622 : Solved ⟨9,0x50412221181412110f,1,0x1000000000000000000000000⟩ :=
  overfull 4 (by decide +kernel)
theorem n08623 : Solved ⟨9,0x60412221181412110f,1,0x0⟩ :=
  fork (s:=⟨9,0x60412221181412110f,1,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n08611 : Solved ⟨8,0x412221181412110f,2,0x1000101140000000000000000⟩ :=
  fork (s:=⟨8,0x412221181412110f,2,0x1000101140000000000000000⟩) (includeChild 66 n08612 (includeChild 68 n08617 (includeChild 72 n08621 (includeChild 80 n08622 (includeChild 96 n08623 (noneLeft _)))))) (by decide +kernel)
theorem n08624 : Solved ⟨8,0x422221181412110f,2,0x1000101100000000000000000⟩ :=
  smaller 0x75643120 0x6543201 7 (by decide +kernel)
theorem n08627 : Solved ⟨10,0x5048442221181412110f,0,0x1000000000000000000000000⟩ :=
  overfull 4 (by decide +kernel)
theorem n08628 : Solved ⟨10,0x6048442221181412110f,0,0x0⟩ :=
  identify 612 0xedcfba9658473210 0x5326104 (by decide +kernel)
theorem n08626 : Solved ⟨9,0x48442221181412110f,1,0x1000100000000000000000000⟩ :=
  fork (s:=⟨9,0x48442221181412110f,1,0x1000100000000000000000000⟩) (includeChild 80 n08627 (includeChild 96 n08628 (noneLeft _))) (by decide +kernel)
theorem n08629 : Solved ⟨9,0x50442221181412110f,1,0x1000000000000000000000000⟩ :=
  overfull 4 (by decide +kernel)
theorem n08630 : Solved ⟨9,0x60442221181412110f,1,0x0⟩ :=
  fork (s:=⟨9,0x60442221181412110f,1,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n08625 : Solved ⟨8,0x442221181412110f,2,0x1000101000000000000000000⟩ :=
  fork (s:=⟨8,0x442221181412110f,2,0x1000101000000000000000000⟩) (includeChild 72 n08626 (includeChild 80 n08629 (includeChild 96 n08630 (noneLeft _)))) (by decide +kernel)
theorem n08631 : Solved ⟨8,0x482221181412110f,2,0x1000100000000000000000000⟩ :=
  smaller 0x76534210 0x6542310 7 (by decide +kernel)
theorem n08632 : Solved ⟨8,0x502221181412110f,2,0x1000000000000000000000000⟩ :=
  overfull 4 (by decide +kernel)
theorem n08633 : Solved ⟨8,0x602221181412110f,2,0x0⟩ :=
  fork (s:=⟨8,0x602221181412110f,2,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n08585 : Solved ⟨7,0x2221181412110f,3,0x1000101160001011000000000⟩ :=
  fork (s:=⟨7,0x2221181412110f,3,0x1000101160001011000000000⟩) (includeChild 36 n08586 (includeChild 40 n08609 (includeChild 48 n08610 (includeChild 65 n08611 (includeChild 66 n08624 (includeChild 68 n08625 (includeChild 72 n08631 (includeChild 80 n08632 (includeChild 96 n08633 (noneLeft _)))))))))) (by decide +kernel)
theorem n08634 : Solved ⟨7,0x2421181412110f,3,0x1000101160001010000000000⟩ :=
  smaller 0x6542310 0x6543120 6 (by decide +kernel)
theorem n08635 : Solved ⟨7,0x2821181412110f,3,0x1000101160001000000000000⟩ :=
  smaller 0x6534210 0x6542310 6 (by decide +kernel)
theorem n08636 : Solved ⟨7,0x3021181412110f,3,0x1000101160000000000000000⟩ :=
  overfull 4 (by decide +kernel)
theorem n08638 : Solved ⟨8,0x424121181412110f,2,0x1000101100000000000000000⟩ :=
  smaller 0x57643210 0x5643210 6 (by decide +kernel)
theorem n08639 : Solved ⟨8,0x444121181412110f,2,0x1000101000000000000000000⟩ :=
  smaller 0x57643210 0x5643210 6 (by decide +kernel)
theorem n08640 : Solved ⟨8,0x484121181412110f,2,0x1000100000000000000000000⟩ :=
  smaller 0x57643210 0x5643210 6 (by decide +kernel)
theorem n08641 : Solved ⟨8,0x504121181412110f,2,0x1000000000000000000000000⟩ :=
  overfull 4 (by decide +kernel)
theorem n08642 : Solved ⟨8,0x604121181412110f,2,0x0⟩ :=
  fork (s:=⟨8,0x604121181412110f,2,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n08637 : Solved ⟨7,0x4121181412110f,3,0x1000101140000000000000000⟩ :=
  fork (s:=⟨7,0x4121181412110f,3,0x1000101140000000000000000⟩) (includeChild 66 n08638 (includeChild 68 n08639 (includeChild 72 n08640 (includeChild 80 n08641 (includeChild 96 n08642 (noneLeft _)))))) (by decide +kernel)
theorem n08644 : Solved ⟨8,0x444221181412110f,2,0x1000101000000000000000000⟩ :=
  smaller 0x57643120 0x5643201 6 (by decide +kernel)
theorem n08645 : Solved ⟨8,0x484221181412110f,2,0x1000100000000000000000000⟩ :=
  smaller 0x76534210 0x6542310 7 (by decide +kernel)
theorem n08646 : Solved ⟨8,0x504221181412110f,2,0x1000000000000000000000000⟩ :=
  overfull 4 (by decide +kernel)
theorem n08647 : Solved ⟨8,0x604221181412110f,2,0x0⟩ :=
  fork (s:=⟨8,0x604221181412110f,2,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n08643 : Solved ⟨7,0x4221181412110f,3,0x1000101100000000000000000⟩ :=
  fork (s:=⟨7,0x4221181412110f,3,0x1000101100000000000000000⟩) (includeChild 68 n08644 (includeChild 72 n08645 (includeChild 80 n08646 (includeChild 96 n08647 (noneLeft _))))) (by decide +kernel)
theorem n08648 : Solved ⟨7,0x4421181412110f,3,0x1000101000000000000000000⟩ :=
  smaller 0x6542310 0x6543120 6 (by decide +kernel)
theorem n08649 : Solved ⟨7,0x4821181412110f,3,0x1000100000000000000000000⟩ :=
  smaller 0x6534210 0x6542310 6 (by decide +kernel)
theorem n08650 : Solved ⟨7,0x5021181412110f,3,0x1000000000000000000000000⟩ :=
  overfull 4 (by decide +kernel)
theorem n08651 : Solved ⟨7,0x6021181412110f,3,0x0⟩ :=
  fork (s:=⟨7,0x6021181412110f,3,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n08584 : Solved ⟨6,0x21181412110f,4,0x1000101160001011400000000⟩ :=
  fork (s:=⟨6,0x21181412110f,4,0x1000101160001011400000000⟩) (includeChild 34 n08585 (includeChild 36 n08634 (includeChild 40 n08635 (includeChild 48 n08636 (includeChild 65 n08637 (includeChild 66 n08643 (includeChild 68 n08648 (includeChild 72 n08649 (includeChild 80 n08650 (includeChild 96 n08651 (noneLeft _))))))))))) (by decide +kernel)
theorem n08652 : Solved ⟨6,0x22181412110f,4,0x1000101160001011000000000⟩ :=
  smaller 0x543120 0x6543201 5 (by decide +kernel)
theorem n08653 : Solved ⟨6,0x24181412110f,4,0x1000101160001010000000000⟩ :=
  smaller 0x542310 0x6543120 5 (by decide +kernel)
theorem n08654 : Solved ⟨6,0x28181412110f,4,0x1000101160001000000000000⟩ :=
  smaller 0x534210 0x6542310 5 (by decide +kernel)
theorem n08655 : Solved ⟨6,0x30181412110f,4,0x1000101160000000000000000⟩ :=
  overfull 4 (by decide +kernel)
theorem n08656 : Solved ⟨6,0x41181412110f,4,0x1000101140000000000000000⟩ :=
  smaller 0x543210 0x5643210 5 (by decide +kernel)
theorem n08657 : Solved ⟨6,0x42181412110f,4,0x1000101100000000000000000⟩ :=
  smaller 0x543210 0x5643210 5 (by decide +kernel)
theorem n08658 : Solved ⟨6,0x44181412110f,4,0x1000101000000000000000000⟩ :=
  smaller 0x543210 0x5643210 5 (by decide +kernel)
theorem n08659 : Solved ⟨6,0x48181412110f,4,0x1000100000000000000000000⟩ :=
  smaller 0x543210 0x5643210 5 (by decide +kernel)
theorem n08660 : Solved ⟨6,0x50181412110f,4,0x1000000000000000000000000⟩ :=
  overfull 4 (by decide +kernel)
theorem n08661 : Solved ⟨6,0x60181412110f,4,0x0⟩ :=
  fork (s:=⟨6,0x60181412110f,4,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n08583 : Solved ⟨5,0x181412110f,5,0x1000101160001011600000000⟩ :=
  fork (s:=⟨5,0x181412110f,5,0x1000101160001011600000000⟩) (includeChild 33 n08584 (includeChild 34 n08652 (includeChild 36 n08653 (includeChild 40 n08654 (includeChild 48 n08655 (includeChild 65 n08656 (includeChild 66 n08657 (includeChild 68 n08658 (includeChild 72 n08659 (includeChild 80 n08660 (includeChild 96 n08661 (noneLeft _)))))))))))) (by decide +kernel)
end Prism.Frontier
end

section
set_option genInjectivity false
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 16384
namespace Prism.Frontier
theorem n08665 : Solved ⟨8,0x282422211412110f,2,0x1000101160001000000000000⟩ :=
  smaller 0x32176540 0x6453210 4 (by decide +kernel)
theorem n08668 : Solved ⟨10,0x4241302422211412110f,0,0x1000101100000000000000000⟩ :=
  identify 926 0xdcbfea9863754210 0x3625410 (by decide +kernel)
theorem n08669 : Solved ⟨10,0x4441302422211412110f,0,0x1000101000000000000000000⟩ :=
  smaller 0x9875642310 0x6543120 9 (by decide +kernel)
theorem n08670 : Solved ⟨10,0x4841302422211412110f,0,0x1000100000000000000000000⟩ :=
  identify 955 0xfedcba9836257140 0x6321450 (by decide +kernel)
theorem n08671 : Solved ⟨10,0x5041302422211412110f,0,0x1000000000000000000000000⟩ :=
  overfull 4 (by decide +kernel)
theorem n08672 : Solved ⟨10,0x6041302422211412110f,0,0x0⟩ :=
  overfull 5 (by decide +kernel)
theorem n08667 : Solved ⟨9,0x41302422211412110f,1,0x1000101140000000000000000⟩ :=
  fork (s:=⟨9,0x41302422211412110f,1,0x1000101140000000000000000⟩) (includeChild 66 n08668 (includeChild 68 n08669 (includeChild 72 n08670 (includeChild 80 n08671 (includeChild 96 n08672 (noneLeft _)))))) (by decide +kernel)
theorem n08673 : Solved ⟨9,0x42302422211412110f,1,0x1000101100000000000000000⟩ :=
  smaller 0x876453120 0x6543201 8 (by decide +kernel)
theorem n08674 : Solved ⟨9,0x44302422211412110f,1,0x1000101000000000000000000⟩ :=
  smaller 0x875642310 0x6543120 8 (by decide +kernel)
theorem n08676 : Solved ⟨10,0x5048302422211412110f,0,0x1000000000000000000000000⟩ :=
  overfull 4 (by decide +kernel)
theorem n08677 : Solved ⟨10,0x6048302422211412110f,0,0x0⟩ :=
  overfull 5 (by decide +kernel)
theorem n08675 : Solved ⟨9,0x48302422211412110f,1,0x1000100000000000000000000⟩ :=
  fork (s:=⟨9,0x48302422211412110f,1,0x1000100000000000000000000⟩) (includeChild 80 n08676 (includeChild 96 n08677 (noneLeft _))) (by decide +kernel)
theorem n08678 : Solved ⟨9,0x50302422211412110f,1,0x1000000000000000000000000⟩ :=
  overfull 4 (by decide +kernel)
theorem n08679 : Solved ⟨9,0x60302422211412110f,1,0x0⟩ :=
  overfull 5 (by decide +kernel)
theorem n08666 : Solved ⟨8,0x302422211412110f,2,0x1000101160000000000000000⟩ :=
  fork (s:=⟨8,0x302422211412110f,2,0x1000101160000000000000000⟩) (includeChild 65 n08667 (includeChild 66 n08673 (includeChild 68 n08674 (includeChild 72 n08675 (includeChild 80 n08678 (includeChild 96 n08679 (noneLeft _))))))) (by decide +kernel)
theorem n08682 : Solved ⟨10,0x4442412422211412110f,0,0x1000101000000000000000000⟩ :=
  identify 531 0xcbaedf6543219870 0x3546210 (by decide +kernel)
theorem n08683 : Solved ⟨10,0x4842412422211412110f,0,0x1000100000000000000000000⟩ :=
  identify 682 0xcbedfa9654321870 0x3546210 (by decide +kernel)
theorem n08684 : Solved ⟨10,0x5042412422211412110f,0,0x1000000000000000000000000⟩ :=
  identify 805 0xdcbfea9876543210 0x3652410 (by decide +kernel)
theorem n08685 : Solved ⟨10,0x6042412422211412110f,0,0x0⟩ :=
  smaller 0x9873216540 0x6453210 9 (by decide +kernel)
theorem n08681 : Solved ⟨9,0x42412422211412110f,1,0x1000101100000000000000000⟩ :=
  fork (s:=⟨9,0x42412422211412110f,1,0x1000101100000000000000000⟩) (includeChild 68 n08682 (includeChild 72 n08683 (includeChild 80 n08684 (includeChild 96 n08685 (noneLeft _))))) (by decide +kernel)
theorem n08686 : Solved ⟨9,0x44412422211412110f,1,0x1000101000000000000000000⟩ :=
  smaller 0x875642310 0x6543120 8 (by decide +kernel)
theorem n08688 : Solved ⟨10,0x5048412422211412110f,0,0x1000000000000000000000000⟩ :=
  identify 883 0xdcefba8654973210 0x3562140 (by decide +kernel)
theorem n08689 : Solved ⟨10,0x6048412422211412110f,0,0x0⟩ :=
  smaller 0x9873216540 0x6453210 9 (by decide +kernel)
theorem n08687 : Solved ⟨9,0x48412422211412110f,1,0x1000100000000000000000000⟩ :=
  fork (s:=⟨9,0x48412422211412110f,1,0x1000100000000000000000000⟩) (includeChild 80 n08688 (includeChild 96 n08689 (noneLeft _))) (by decide +kernel)
theorem n08691 : Solved ⟨10,0x6050412422211412110f,0,0x0⟩ :=
  identify 935 0xedcfba8973625140 0x3621450 (by decide +kernel)
theorem n08690 : Solved ⟨9,0x50412422211412110f,1,0x1000000000000000000000000⟩ :=
  fork (s:=⟨9,0x50412422211412110f,1,0x1000000000000000000000000⟩) (includeChild 96 n08691 (noneLeft _)) (by decide +kernel)
theorem n08692 : Solved ⟨9,0x60412422211412110f,1,0x0⟩ :=
  smaller 0x873216540 0x6453210 8 (by decide +kernel)
theorem n08680 : Solved ⟨8,0x412422211412110f,2,0x1000101140000000000000000⟩ :=
  fork (s:=⟨8,0x412422211412110f,2,0x1000101140000000000000000⟩) (includeChild 66 n08681 (includeChild 68 n08686 (includeChild 72 n08687 (includeChild 80 n08690 (includeChild 96 n08692 (noneLeft _)))))) (by decide +kernel)
theorem n08693 : Solved ⟨8,0x422422211412110f,2,0x1000101100000000000000000⟩ :=
  smaller 0x76453120 0x6543201 7 (by decide +kernel)
theorem n08694 : Solved ⟨8,0x442422211412110f,2,0x1000101000000000000000000⟩ :=
  smaller 0x75642310 0x6543120 7 (by decide +kernel)
theorem n08697 : Solved ⟨10,0x6050482422211412110f,0,0x0⟩ :=
  identify 970 0xedfcba7986352410 0x3621054 (by decide +kernel)
theorem n08696 : Solved ⟨9,0x50482422211412110f,1,0x1000000000000000000000000⟩ :=
  fork (s:=⟨9,0x50482422211412110f,1,0x1000000000000000000000000⟩) (includeChild 96 n08697 (noneLeft _)) (by decide +kernel)
theorem n08698 : Solved ⟨9,0x60482422211412110f,1,0x0⟩ :=
  smaller 0x873216540 0x6453210 8 (by decide +kernel)
theorem n08695 : Solved ⟨8,0x482422211412110f,2,0x1000100000000000000000000⟩ :=
  fork (s:=⟨8,0x482422211412110f,2,0x1000100000000000000000000⟩) (includeChild 80 n08696 (includeChild 96 n08698 (noneLeft _))) (by decide +kernel)
theorem n08700 : Solved ⟨9,0x60502422211412110f,1,0x0⟩ :=
  fork (s:=⟨9,0x60502422211412110f,1,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n08699 : Solved ⟨8,0x502422211412110f,2,0x1000000000000000000000000⟩ :=
  fork (s:=⟨8,0x502422211412110f,2,0x1000000000000000000000000⟩) (includeChild 96 n08700 (noneLeft _)) (by decide +kernel)
theorem n08701 : Solved ⟨8,0x602422211412110f,2,0x0⟩ :=
  smaller 0x73216540 0x6453210 7 (by decide +kernel)
theorem n08664 : Solved ⟨7,0x2422211412110f,3,0x1000101160001010000000000⟩ :=
  fork (s:=⟨7,0x2422211412110f,3,0x1000101160001010000000000⟩) (includeChild 40 n08665 (includeChild 48 n08666 (includeChild 65 n08680 (includeChild 66 n08693 (includeChild 68 n08694 (includeChild 72 n08695 (includeChild 80 n08699 (includeChild 96 n08701 (noneLeft _))))))))) (by decide +kernel)
theorem n08705 : Solved ⟨10,0x4241302822211412110f,0,0x1000101100000000000000000⟩ :=
  identify 171 0xfedcba9863721540 0x6324510 (by decide +kernel)
theorem n08706 : Solved ⟨10,0x4441302822211412110f,0,0x1000101000000000000000000⟩ :=
  identify 577 0xfedcab9862537140 0x6312450 (by decide +kernel)
theorem n08707 : Solved ⟨10,0x4841302822211412110f,0,0x1000100000000000000000000⟩ :=
  smaller 0x9873216540 0x6452310 9 (by decide +kernel)
theorem n08708 : Solved ⟨10,0x5041302822211412110f,0,0x1000000000000000000000000⟩ :=
  overfull 4 (by decide +kernel)
theorem n08709 : Solved ⟨10,0x6041302822211412110f,0,0x0⟩ :=
  overfull 5 (by decide +kernel)
theorem n08704 : Solved ⟨9,0x41302822211412110f,1,0x1000101140000000000000000⟩ :=
  fork (s:=⟨9,0x41302822211412110f,1,0x1000101140000000000000000⟩) (includeChild 66 n08705 (includeChild 68 n08706 (includeChild 72 n08707 (includeChild 80 n08708 (includeChild 96 n08709 (noneLeft _)))))) (by decide +kernel)
theorem n08710 : Solved ⟨9,0x42302822211412110f,1,0x1000101100000000000000000⟩ :=
  smaller 0x876453120 0x6543201 8 (by decide +kernel)
theorem n08712 : Solved ⟨10,0x4844302822211412110f,0,0x1000100000000000000000000⟩ :=
  identify 602 0xfebadc9825146370 0x6103245 (by decide +kernel)
theorem n08713 : Solved ⟨10,0x5044302822211412110f,0,0x1000000000000000000000000⟩ :=
  overfull 4 (by decide +kernel)
theorem n08714 : Solved ⟨10,0x6044302822211412110f,0,0x0⟩ :=
  overfull 5 (by decide +kernel)
theorem n08711 : Solved ⟨9,0x44302822211412110f,1,0x1000101000000000000000000⟩ :=
  fork (s:=⟨9,0x44302822211412110f,1,0x1000101000000000000000000⟩) (includeChild 72 n08712 (includeChild 80 n08713 (includeChild 96 n08714 (noneLeft _)))) (by decide +kernel)
theorem n08715 : Solved ⟨9,0x48302822211412110f,1,0x1000100000000000000000000⟩ :=
  smaller 0x873216540 0x6452310 8 (by decide +kernel)
theorem n08716 : Solved ⟨9,0x50302822211412110f,1,0x1000000000000000000000000⟩ :=
  overfull 4 (by decide +kernel)
theorem n08717 : Solved ⟨9,0x60302822211412110f,1,0x0⟩ :=
  overfull 5 (by decide +kernel)
theorem n08703 : Solved ⟨8,0x302822211412110f,2,0x1000101160000000000000000⟩ :=
  fork (s:=⟨8,0x302822211412110f,2,0x1000101160000000000000000⟩) (includeChild 65 n08704 (includeChild 66 n08710 (includeChild 68 n08711 (includeChild 72 n08715 (includeChild 80 n08716 (includeChild 96 n08717 (noneLeft _))))))) (by decide +kernel)
theorem n08720 : Solved ⟨10,0x4442412822211412110f,0,0x1000101000000000000000000⟩ :=
  smaller 0x6549873210 0x5643210 6 (by decide +kernel)
theorem n08721 : Solved ⟨10,0x4842412822211412110f,0,0x1000100000000000000000000⟩ :=
  smaller 0x9873216540 0x6452310 9 (by decide +kernel)
theorem n08722 : Solved ⟨10,0x5042412822211412110f,0,0x1000000000000000000000000⟩ :=
  identify 1054 0xbadcfe3698754210 0x2365410 (by decide +kernel)
theorem n08723 : Solved ⟨10,0x6042412822211412110f,0,0x0⟩ :=
  smaller 0x9873216540 0x6452310 9 (by decide +kernel)
theorem n08719 : Solved ⟨9,0x42412822211412110f,1,0x1000101100000000000000000⟩ :=
  fork (s:=⟨9,0x42412822211412110f,1,0x1000101100000000000000000⟩) (includeChild 68 n08720 (includeChild 72 n08721 (includeChild 80 n08722 (includeChild 96 n08723 (noneLeft _))))) (by decide +kernel)
theorem n08725 : Solved ⟨10,0x4844412822211412110f,0,0x1000100000000000000000000⟩ :=
  identify 281 0xdefcba3216549870 0x4563210 (by decide +kernel)
theorem n08726 : Solved ⟨10,0x5044412822211412110f,0,0x1000000000000000000000000⟩ :=
  identify 882 0xdcfeab6897542310 0x3651240 (by decide +kernel)
theorem n08727 : Solved ⟨10,0x6044412822211412110f,0,0x0⟩ :=
  identify 848 0xdcfeab6897231540 0x3641250 (by decide +kernel)
theorem n08724 : Solved ⟨9,0x44412822211412110f,1,0x1000101000000000000000000⟩ :=
  fork (s:=⟨9,0x44412822211412110f,1,0x1000101000000000000000000⟩) (includeChild 72 n08725 (includeChild 80 n08726 (includeChild 96 n08727 (noneLeft _)))) (by decide +kernel)
theorem n08728 : Solved ⟨9,0x48412822211412110f,1,0x1000100000000000000000000⟩ :=
  smaller 0x873216540 0x6452310 8 (by decide +kernel)
theorem n08730 : Solved ⟨10,0x6050412822211412110f,0,0x0⟩ :=
  identify 1110 0xedcbfa6389725140 0x3261450 (by decide +kernel)
theorem n08729 : Solved ⟨9,0x50412822211412110f,1,0x1000000000000000000000000⟩ :=
  fork (s:=⟨9,0x50412822211412110f,1,0x1000000000000000000000000⟩) (includeChild 96 n08730 (noneLeft _)) (by decide +kernel)
theorem n08731 : Solved ⟨9,0x60412822211412110f,1,0x0⟩ :=
  smaller 0x873216540 0x6452310 8 (by decide +kernel)
theorem n08718 : Solved ⟨8,0x412822211412110f,2,0x1000101140000000000000000⟩ :=
  fork (s:=⟨8,0x412822211412110f,2,0x1000101140000000000000000⟩) (includeChild 66 n08719 (includeChild 68 n08724 (includeChild 72 n08728 (includeChild 80 n08729 (includeChild 96 n08731 (noneLeft _)))))) (by decide +kernel)
theorem n08732 : Solved ⟨8,0x422822211412110f,2,0x1000101100000000000000000⟩ :=
  smaller 0x76453120 0x6543201 7 (by decide +kernel)
theorem n08735 : Solved ⟨10,0x5048442822211412110f,0,0x1000000000000000000000000⟩ :=
  identify 312 0xfebacd7895462130 0x6510234 (by decide +kernel)
theorem n08736 : Solved ⟨10,0x6048442822211412110f,0,0x0⟩ :=
  smaller 0x9783216540 0x6452310 9 (by decide +kernel)
theorem n08734 : Solved ⟨9,0x48442822211412110f,1,0x1000100000000000000000000⟩ :=
  fork (s:=⟨9,0x48442822211412110f,1,0x1000100000000000000000000⟩) (includeChild 80 n08735 (includeChild 96 n08736 (noneLeft _))) (by decide +kernel)
theorem n08738 : Solved ⟨10,0x6050442822211412110f,0,0x0⟩ :=
  identify 942 0xedfbac6789251430 0x3610245 (by decide +kernel)
theorem n08737 : Solved ⟨9,0x50442822211412110f,1,0x1000000000000000000000000⟩ :=
  fork (s:=⟨9,0x50442822211412110f,1,0x1000000000000000000000000⟩) (includeChild 96 n08738 (noneLeft _)) (by decide +kernel)
theorem n08739 : Solved ⟨9,0x60442822211412110f,1,0x0⟩ :=
  fork (s:=⟨9,0x60442822211412110f,1,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n08733 : Solved ⟨8,0x442822211412110f,2,0x1000101000000000000000000⟩ :=
  fork (s:=⟨8,0x442822211412110f,2,0x1000101000000000000000000⟩) (includeChild 72 n08734 (includeChild 80 n08737 (includeChild 96 n08739 (noneLeft _)))) (by decide +kernel)
theorem n08740 : Solved ⟨8,0x482822211412110f,2,0x1000100000000000000000000⟩ :=
  smaller 0x73216540 0x6452310 7 (by decide +kernel)
theorem n08742 : Solved ⟨9,0x60502822211412110f,1,0x0⟩ :=
  fork (s:=⟨9,0x60502822211412110f,1,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n08741 : Solved ⟨8,0x502822211412110f,2,0x1000000000000000000000000⟩ :=
  fork (s:=⟨8,0x502822211412110f,2,0x1000000000000000000000000⟩) (includeChild 96 n08742 (noneLeft _)) (by decide +kernel)
theorem n08743 : Solved ⟨8,0x602822211412110f,2,0x0⟩ :=
  smaller 0x73216540 0x6452310 7 (by decide +kernel)
theorem n08702 : Solved ⟨7,0x2822211412110f,3,0x1000101160001000000000000⟩ :=
  fork (s:=⟨7,0x2822211412110f,3,0x1000101160001000000000000⟩) (includeChild 48 n08703 (includeChild 65 n08718 (includeChild 66 n08732 (includeChild 68 n08733 (includeChild 72 n08740 (includeChild 80 n08741 (includeChild 96 n08743 (noneLeft _)))))))) (by decide +kernel)
theorem n08747 : Solved ⟨10,0x4442413022211412110f,0,0x1000101000000000000000000⟩ :=
  smaller 0x6549873210 0x5643210 6 (by decide +kernel)
theorem n08748 : Solved ⟨10,0x4842413022211412110f,0,0x1000100000000000000000000⟩ :=
  smaller 0x6549873210 0x5643210 6 (by decide +kernel)
theorem n08749 : Solved ⟨10,0x5042413022211412110f,0,0x1000000000000000000000000⟩ :=
  overfull 4 (by decide +kernel)
theorem n08750 : Solved ⟨10,0x6042413022211412110f,0,0x0⟩ :=
  identify 1049 0xedcbaf3987654210 0x3265410 (by decide +kernel)
theorem n08746 : Solved ⟨9,0x42413022211412110f,1,0x1000101100000000000000000⟩ :=
  fork (s:=⟨9,0x42413022211412110f,1,0x1000101100000000000000000⟩) (includeChild 68 n08747 (includeChild 72 n08748 (includeChild 80 n08749 (includeChild 96 n08750 (noneLeft _))))) (by decide +kernel)
theorem n08752 : Solved ⟨10,0x4844413022211412110f,0,0x1000100000000000000000000⟩ :=
  smaller 0x6549872310 0x5643120 6 (by decide +kernel)
theorem n08753 : Solved ⟨10,0x5044413022211412110f,0,0x1000000000000000000000000⟩ :=
  overfull 4 (by decide +kernel)
theorem n08754 : Solved ⟨10,0x6044413022211412110f,0,0x0⟩ :=
  identify 937 0xedcfab8972536140 0x3612450 (by decide +kernel)
theorem n08751 : Solved ⟨9,0x44413022211412110f,1,0x1000101000000000000000000⟩ :=
  fork (s:=⟨9,0x44413022211412110f,1,0x1000101000000000000000000⟩) (includeChild 72 n08752 (includeChild 80 n08753 (includeChild 96 n08754 (noneLeft _)))) (by decide +kernel)
theorem n08756 : Solved ⟨10,0x5048413022211412110f,0,0x1000000000000000000000000⟩ :=
  overfull 4 (by decide +kernel)
theorem n08757 : Solved ⟨10,0x6048413022211412110f,0,0x0⟩ :=
  identify 1112 0xcbedfa3897526410 0x2361540 (by decide +kernel)
theorem n08755 : Solved ⟨9,0x48413022211412110f,1,0x1000100000000000000000000⟩ :=
  fork (s:=⟨9,0x48413022211412110f,1,0x1000100000000000000000000⟩) (includeChild 80 n08756 (includeChild 96 n08757 (noneLeft _))) (by decide +kernel)
theorem n08758 : Solved ⟨9,0x50413022211412110f,1,0x1000000000000000000000000⟩ :=
  overfull 4 (by decide +kernel)
theorem n08759 : Solved ⟨9,0x60413022211412110f,1,0x0⟩ :=
  fork (s:=⟨9,0x60413022211412110f,1,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n08745 : Solved ⟨8,0x413022211412110f,2,0x1000101140000000000000000⟩ :=
  fork (s:=⟨8,0x413022211412110f,2,0x1000101140000000000000000⟩) (includeChild 66 n08746 (includeChild 68 n08751 (includeChild 72 n08755 (includeChild 80 n08758 (includeChild 96 n08759 (noneLeft _)))))) (by decide +kernel)
theorem n08760 : Solved ⟨8,0x423022211412110f,2,0x1000101100000000000000000⟩ :=
  smaller 0x76453120 0x6543201 7 (by decide +kernel)
theorem n08763 : Solved ⟨10,0x5048443022211412110f,0,0x1000000000000000000000000⟩ :=
  overfull 4 (by decide +kernel)
theorem n08764 : Solved ⟨10,0x6048443022211412110f,0,0x0⟩ :=
  identify 971 0xedfbac8792514360 0x3610245 (by decide +kernel)
theorem n08762 : Solved ⟨9,0x48443022211412110f,1,0x1000100000000000000000000⟩ :=
  fork (s:=⟨9,0x48443022211412110f,1,0x1000100000000000000000000⟩) (includeChild 80 n08763 (includeChild 96 n08764 (noneLeft _))) (by decide +kernel)
theorem n08765 : Solved ⟨9,0x50443022211412110f,1,0x1000000000000000000000000⟩ :=
  overfull 4 (by decide +kernel)
theorem n08766 : Solved ⟨9,0x60443022211412110f,1,0x0⟩ :=
  fork (s:=⟨9,0x60443022211412110f,1,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n08761 : Solved ⟨8,0x443022211412110f,2,0x1000101000000000000000000⟩ :=
  fork (s:=⟨8,0x443022211412110f,2,0x1000101000000000000000000⟩) (includeChild 72 n08762 (includeChild 80 n08765 (includeChild 96 n08766 (noneLeft _)))) (by decide +kernel)
theorem n08768 : Solved ⟨9,0x50483022211412110f,1,0x1000000000000000000000000⟩ :=
  overfull 4 (by decide +kernel)
theorem n08769 : Solved ⟨9,0x60483022211412110f,1,0x0⟩ :=
  fork (s:=⟨9,0x60483022211412110f,1,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n08767 : Solved ⟨8,0x483022211412110f,2,0x1000100000000000000000000⟩ :=
  fork (s:=⟨8,0x483022211412110f,2,0x1000100000000000000000000⟩) (includeChild 80 n08768 (includeChild 96 n08769 (noneLeft _))) (by decide +kernel)
theorem n08770 : Solved ⟨8,0x503022211412110f,2,0x1000000000000000000000000⟩ :=
  overfull 4 (by decide +kernel)
theorem n08771 : Solved ⟨8,0x603022211412110f,2,0x0⟩ :=
  fork (s:=⟨8,0x603022211412110f,2,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n08744 : Solved ⟨7,0x3022211412110f,3,0x1000101160000000000000000⟩ :=
  fork (s:=⟨7,0x3022211412110f,3,0x1000101160000000000000000⟩) (includeChild 65 n08745 (includeChild 66 n08760 (includeChild 68 n08761 (includeChild 72 n08767 (includeChild 80 n08770 (includeChild 96 n08771 (noneLeft _))))))) (by decide +kernel)
theorem n08774 : Solved ⟨9,0x44424122211412110f,1,0x1000101000000000000000000⟩ :=
  smaller 0x548763210 0x5643210 6 (by decide +kernel)
theorem n08775 : Solved ⟨9,0x48424122211412110f,1,0x1000100000000000000000000⟩ :=
  smaller 0x548763210 0x5643210 6 (by decide +kernel)
theorem n08776 : Solved ⟨9,0x50424122211412110f,1,0x1000000000000000000000000⟩ :=
  smaller 0x548763210 0x5643210 6 (by decide +kernel)
theorem n08777 : Solved ⟨9,0x60424122211412110f,1,0x0⟩ :=
  fork (s:=⟨9,0x60424122211412110f,1,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n08773 : Solved ⟨8,0x424122211412110f,2,0x1000101100000000000000000⟩ :=
  fork (s:=⟨8,0x424122211412110f,2,0x1000101100000000000000000⟩) (includeChild 68 n08774 (includeChild 72 n08775 (includeChild 80 n08776 (includeChild 96 n08777 (noneLeft _))))) (by decide +kernel)
theorem n08779 : Solved ⟨9,0x48444122211412110f,1,0x1000100000000000000000000⟩ :=
  smaller 0x548762310 0x5643120 6 (by decide +kernel)
theorem n08780 : Solved ⟨9,0x50444122211412110f,1,0x1000000000000000000000000⟩ :=
  smaller 0x548762310 0x5643120 6 (by decide +kernel)
theorem n08781 : Solved ⟨9,0x60444122211412110f,1,0x0⟩ :=
  fork (s:=⟨9,0x60444122211412110f,1,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n08778 : Solved ⟨8,0x444122211412110f,2,0x1000101000000000000000000⟩ :=
  fork (s:=⟨8,0x444122211412110f,2,0x1000101000000000000000000⟩) (includeChild 72 n08779 (includeChild 80 n08780 (includeChild 96 n08781 (noneLeft _)))) (by decide +kernel)
theorem n08784 : Solved ⟨10,0x6050484122211412110f,0,0x0⟩ :=
  identify 1111 0xedcbfa7359428160 0x3251460 (by decide +kernel)
theorem n08783 : Solved ⟨9,0x50484122211412110f,1,0x1000000000000000000000000⟩ :=
  fork (s:=⟨9,0x50484122211412110f,1,0x1000000000000000000000000⟩) (includeChild 96 n08784 (noneLeft _)) (by decide +kernel)
theorem n08785 : Solved ⟨9,0x60484122211412110f,1,0x0⟩ :=
  fork (s:=⟨9,0x60484122211412110f,1,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n08782 : Solved ⟨8,0x484122211412110f,2,0x1000100000000000000000000⟩ :=
  fork (s:=⟨8,0x484122211412110f,2,0x1000100000000000000000000⟩) (includeChild 80 n08783 (includeChild 96 n08785 (noneLeft _))) (by decide +kernel)
theorem n08787 : Solved ⟨9,0x60504122211412110f,1,0x0⟩ :=
  fork (s:=⟨9,0x60504122211412110f,1,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n08786 : Solved ⟨8,0x504122211412110f,2,0x1000000000000000000000000⟩ :=
  fork (s:=⟨8,0x504122211412110f,2,0x1000000000000000000000000⟩) (includeChild 96 n08787 (noneLeft _)) (by decide +kernel)
theorem n08788 : Solved ⟨8,0x604122211412110f,2,0x0⟩ :=
  fork (s:=⟨8,0x604122211412110f,2,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n08772 : Solved ⟨7,0x4122211412110f,3,0x1000101140000000000000000⟩ :=
  fork (s:=⟨7,0x4122211412110f,3,0x1000101140000000000000000⟩) (includeChild 66 n08773 (includeChild 68 n08778 (includeChild 72 n08782 (includeChild 80 n08786 (includeChild 96 n08788 (noneLeft _)))))) (by decide +kernel)
theorem n08789 : Solved ⟨7,0x4222211412110f,3,0x1000101100000000000000000⟩ :=
  smaller 0x6453120 0x6543201 6 (by decide +kernel)
theorem n08793 : Solved ⟨10,0x6050484422211412110f,0,0x0⟩ :=
  identify 943 0xedfcba7549362180 0x3521046 (by decide +kernel)
theorem n08792 : Solved ⟨9,0x50484422211412110f,1,0x1000000000000000000000000⟩ :=
  fork (s:=⟨9,0x50484422211412110f,1,0x1000000000000000000000000⟩) (includeChild 96 n08793 (noneLeft _)) (by decide +kernel)
theorem n08794 : Solved ⟨9,0x60484422211412110f,1,0x0⟩ :=
  fork (s:=⟨9,0x60484422211412110f,1,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n08791 : Solved ⟨8,0x484422211412110f,2,0x1000100000000000000000000⟩ :=
  fork (s:=⟨8,0x484422211412110f,2,0x1000100000000000000000000⟩) (includeChild 80 n08792 (includeChild 96 n08794 (noneLeft _))) (by decide +kernel)
theorem n08796 : Solved ⟨9,0x60504422211412110f,1,0x0⟩ :=
  fork (s:=⟨9,0x60504422211412110f,1,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n08795 : Solved ⟨8,0x504422211412110f,2,0x1000000000000000000000000⟩ :=
  fork (s:=⟨8,0x504422211412110f,2,0x1000000000000000000000000⟩) (includeChild 96 n08796 (noneLeft _)) (by decide +kernel)
theorem n08797 : Solved ⟨8,0x604422211412110f,2,0x0⟩ :=
  fork (s:=⟨8,0x604422211412110f,2,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n08790 : Solved ⟨7,0x4422211412110f,3,0x1000101000000000000000000⟩ :=
  fork (s:=⟨7,0x4422211412110f,3,0x1000101000000000000000000⟩) (includeChild 72 n08791 (includeChild 80 n08795 (includeChild 96 n08797 (noneLeft _)))) (by decide +kernel)
theorem n08800 : Solved ⟨9,0x60504822211412110f,1,0x0⟩ :=
  fork (s:=⟨9,0x60504822211412110f,1,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n08799 : Solved ⟨8,0x504822211412110f,2,0x1000000000000000000000000⟩ :=
  fork (s:=⟨8,0x504822211412110f,2,0x1000000000000000000000000⟩) (includeChild 96 n08800 (noneLeft _)) (by decide +kernel)
theorem n08801 : Solved ⟨8,0x604822211412110f,2,0x0⟩ :=
  fork (s:=⟨8,0x604822211412110f,2,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n08798 : Solved ⟨7,0x4822211412110f,3,0x1000100000000000000000000⟩ :=
  fork (s:=⟨7,0x4822211412110f,3,0x1000100000000000000000000⟩) (includeChild 80 n08799 (includeChild 96 n08801 (noneLeft _))) (by decide +kernel)
theorem n08803 : Solved ⟨8,0x605022211412110f,2,0x0⟩ :=
  fork (s:=⟨8,0x605022211412110f,2,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n08802 : Solved ⟨7,0x5022211412110f,3,0x1000000000000000000000000⟩ :=
  fork (s:=⟨7,0x5022211412110f,3,0x1000000000000000000000000⟩) (includeChild 96 n08803 (noneLeft _)) (by decide +kernel)
theorem n08804 : Solved ⟨7,0x6022211412110f,3,0x0⟩ :=
  fork (s:=⟨7,0x6022211412110f,3,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n08663 : Solved ⟨6,0x22211412110f,4,0x1000101160001011000000000⟩ :=
  fork (s:=⟨6,0x22211412110f,4,0x1000101160001011000000000⟩) (includeChild 36 n08664 (includeChild 40 n08702 (includeChild 48 n08744 (includeChild 65 n08772 (includeChild 66 n08789 (includeChild 68 n08790 (includeChild 72 n08798 (includeChild 80 n08802 (includeChild 96 n08804 (noneLeft _)))))))))) (by decide +kernel)
theorem n08805 : Solved ⟨6,0x24211412110f,4,0x1000101160001010000000000⟩ :=
  smaller 0x542310 0x6543120 5 (by decide +kernel)
theorem n08809 : Solved ⟨9,0x42413028211412110f,1,0x1000101100000000000000000⟩ :=
  smaller 0x654873210 0x5643210 5 (by decide +kernel)
theorem n08810 : Solved ⟨9,0x44413028211412110f,1,0x1000101000000000000000000⟩ :=
  smaller 0x654873210 0x5643210 5 (by decide +kernel)
theorem n08812 : Solved ⟨10,0x5048413028211412110f,0,0x1000000000000000000000000⟩ :=
  overfull 4 (by decide +kernel)
theorem n08813 : Solved ⟨10,0x6048413028211412110f,0,0x0⟩ :=
  identify 1109 0xdcbafe3289756410 0x2163540 (by decide +kernel)
theorem n08811 : Solved ⟨9,0x48413028211412110f,1,0x1000100000000000000000000⟩ :=
  fork (s:=⟨9,0x48413028211412110f,1,0x1000100000000000000000000⟩) (includeChild 80 n08812 (includeChild 96 n08813 (noneLeft _))) (by decide +kernel)
theorem n08814 : Solved ⟨9,0x50413028211412110f,1,0x1000000000000000000000000⟩ :=
  overfull 4 (by decide +kernel)
theorem n08815 : Solved ⟨9,0x60413028211412110f,1,0x0⟩ :=
  fork (s:=⟨9,0x60413028211412110f,1,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n08808 : Solved ⟨8,0x413028211412110f,2,0x1000101140000000000000000⟩ :=
  fork (s:=⟨8,0x413028211412110f,2,0x1000101140000000000000000⟩) (includeChild 66 n08809 (includeChild 68 n08810 (includeChild 72 n08811 (includeChild 80 n08814 (includeChild 96 n08815 (noneLeft _)))))) (by decide +kernel)
theorem n08817 : Solved ⟨9,0x44423028211412110f,1,0x1000101000000000000000000⟩ :=
  smaller 0x654873120 0x5643201 5 (by decide +kernel)
theorem n08819 : Solved ⟨10,0x5048423028211412110f,0,0x1000000000000000000000000⟩ :=
  overfull 4 (by decide +kernel)
theorem n08820 : Solved ⟨10,0x6048423028211412110f,0,0x0⟩ :=
  identify 944 0xdcfabe3789412560 0x2601354 (by decide +kernel)
theorem n08818 : Solved ⟨9,0x48423028211412110f,1,0x1000100000000000000000000⟩ :=
  fork (s:=⟨9,0x48423028211412110f,1,0x1000100000000000000000000⟩) (includeChild 80 n08819 (includeChild 96 n08820 (noneLeft _))) (by decide +kernel)
theorem n08821 : Solved ⟨9,0x50423028211412110f,1,0x1000000000000000000000000⟩ :=
  overfull 4 (by decide +kernel)
theorem n08822 : Solved ⟨9,0x60423028211412110f,1,0x0⟩ :=
  fork (s:=⟨9,0x60423028211412110f,1,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n08816 : Solved ⟨8,0x423028211412110f,2,0x1000101100000000000000000⟩ :=
  fork (s:=⟨8,0x423028211412110f,2,0x1000101100000000000000000⟩) (includeChild 68 n08817 (includeChild 72 n08818 (includeChild 80 n08821 (includeChild 96 n08822 (noneLeft _))))) (by decide +kernel)
theorem n08823 : Solved ⟨8,0x443028211412110f,2,0x1000101000000000000000000⟩ :=
  smaller 0x76542310 0x6543120 7 (by decide +kernel)
theorem n08825 : Solved ⟨9,0x50483028211412110f,1,0x1000000000000000000000000⟩ :=
  overfull 4 (by decide +kernel)
theorem n08826 : Solved ⟨9,0x60483028211412110f,1,0x0⟩ :=
  fork (s:=⟨9,0x60483028211412110f,1,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n08824 : Solved ⟨8,0x483028211412110f,2,0x1000100000000000000000000⟩ :=
  fork (s:=⟨8,0x483028211412110f,2,0x1000100000000000000000000⟩) (includeChild 80 n08825 (includeChild 96 n08826 (noneLeft _))) (by decide +kernel)
theorem n08827 : Solved ⟨8,0x503028211412110f,2,0x1000000000000000000000000⟩ :=
  overfull 4 (by decide +kernel)
theorem n08828 : Solved ⟨8,0x603028211412110f,2,0x0⟩ :=
  fork (s:=⟨8,0x603028211412110f,2,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n08807 : Solved ⟨7,0x3028211412110f,3,0x1000101160000000000000000⟩ :=
  fork (s:=⟨7,0x3028211412110f,3,0x1000101160000000000000000⟩) (includeChild 65 n08808 (includeChild 66 n08816 (includeChild 68 n08823 (includeChild 72 n08824 (includeChild 80 n08827 (includeChild 96 n08828 (noneLeft _))))))) (by decide +kernel)
theorem n08830 : Solved ⟨8,0x424128211412110f,2,0x1000101100000000000000000⟩ :=
  smaller 0x54763210 0x5643210 5 (by decide +kernel)
theorem n08831 : Solved ⟨8,0x444128211412110f,2,0x1000101000000000000000000⟩ :=
  smaller 0x54763210 0x5643210 5 (by decide +kernel)
theorem n08833 : Solved ⟨9,0x50484128211412110f,1,0x1000000000000000000000000⟩ :=
  smaller 0x548763210 0x5643210 6 (by decide +kernel)
theorem n08834 : Solved ⟨9,0x60484128211412110f,1,0x0⟩ :=
  fork (s:=⟨9,0x60484128211412110f,1,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n08832 : Solved ⟨8,0x484128211412110f,2,0x1000100000000000000000000⟩ :=
  fork (s:=⟨8,0x484128211412110f,2,0x1000100000000000000000000⟩) (includeChild 80 n08833 (includeChild 96 n08834 (noneLeft _))) (by decide +kernel)
theorem n08836 : Solved ⟨9,0x60504128211412110f,1,0x0⟩ :=
  fork (s:=⟨9,0x60504128211412110f,1,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n08835 : Solved ⟨8,0x504128211412110f,2,0x1000000000000000000000000⟩ :=
  fork (s:=⟨8,0x504128211412110f,2,0x1000000000000000000000000⟩) (includeChild 96 n08836 (noneLeft _)) (by decide +kernel)
theorem n08837 : Solved ⟨8,0x604128211412110f,2,0x0⟩ :=
  fork (s:=⟨8,0x604128211412110f,2,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n08829 : Solved ⟨7,0x4128211412110f,3,0x1000101140000000000000000⟩ :=
  fork (s:=⟨7,0x4128211412110f,3,0x1000101140000000000000000⟩) (includeChild 66 n08830 (includeChild 68 n08831 (includeChild 72 n08832 (includeChild 80 n08835 (includeChild 96 n08837 (noneLeft _)))))) (by decide +kernel)
theorem n08839 : Solved ⟨8,0x444228211412110f,2,0x1000101000000000000000000⟩ :=
  smaller 0x54763120 0x5643201 5 (by decide +kernel)
theorem n08841 : Solved ⟨9,0x50484228211412110f,1,0x1000000000000000000000000⟩ :=
  smaller 0x548763120 0x5643201 6 (by decide +kernel)
theorem n08842 : Solved ⟨9,0x60484228211412110f,1,0x0⟩ :=
  fork (s:=⟨9,0x60484228211412110f,1,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n08840 : Solved ⟨8,0x484228211412110f,2,0x1000100000000000000000000⟩ :=
  fork (s:=⟨8,0x484228211412110f,2,0x1000100000000000000000000⟩) (includeChild 80 n08841 (includeChild 96 n08842 (noneLeft _))) (by decide +kernel)
theorem n08844 : Solved ⟨9,0x60504228211412110f,1,0x0⟩ :=
  fork (s:=⟨9,0x60504228211412110f,1,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n08843 : Solved ⟨8,0x504228211412110f,2,0x1000000000000000000000000⟩ :=
  fork (s:=⟨8,0x504228211412110f,2,0x1000000000000000000000000⟩) (includeChild 96 n08844 (noneLeft _)) (by decide +kernel)
theorem n08845 : Solved ⟨8,0x604228211412110f,2,0x0⟩ :=
  fork (s:=⟨8,0x604228211412110f,2,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n08838 : Solved ⟨7,0x4228211412110f,3,0x1000101100000000000000000⟩ :=
  fork (s:=⟨7,0x4228211412110f,3,0x1000101100000000000000000⟩) (includeChild 68 n08839 (includeChild 72 n08840 (includeChild 80 n08843 (includeChild 96 n08845 (noneLeft _))))) (by decide +kernel)
theorem n08846 : Solved ⟨7,0x4428211412110f,3,0x1000101000000000000000000⟩ :=
  smaller 0x6542310 0x6543120 6 (by decide +kernel)
theorem n08849 : Solved ⟨9,0x60504828211412110f,1,0x0⟩ :=
  fork (s:=⟨9,0x60504828211412110f,1,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n08848 : Solved ⟨8,0x504828211412110f,2,0x1000000000000000000000000⟩ :=
  fork (s:=⟨8,0x504828211412110f,2,0x1000000000000000000000000⟩) (includeChild 96 n08849 (noneLeft _)) (by decide +kernel)
theorem n08850 : Solved ⟨8,0x604828211412110f,2,0x0⟩ :=
  fork (s:=⟨8,0x604828211412110f,2,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n08847 : Solved ⟨7,0x4828211412110f,3,0x1000100000000000000000000⟩ :=
  fork (s:=⟨7,0x4828211412110f,3,0x1000100000000000000000000⟩) (includeChild 80 n08848 (includeChild 96 n08850 (noneLeft _))) (by decide +kernel)
theorem n08852 : Solved ⟨8,0x605028211412110f,2,0x0⟩ :=
  fork (s:=⟨8,0x605028211412110f,2,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n08851 : Solved ⟨7,0x5028211412110f,3,0x1000000000000000000000000⟩ :=
  fork (s:=⟨7,0x5028211412110f,3,0x1000000000000000000000000⟩) (includeChild 96 n08852 (noneLeft _)) (by decide +kernel)
theorem n08853 : Solved ⟨7,0x6028211412110f,3,0x0⟩ :=
  fork (s:=⟨7,0x6028211412110f,3,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n08806 : Solved ⟨6,0x28211412110f,4,0x1000101160001000000000000⟩ :=
  fork (s:=⟨6,0x28211412110f,4,0x1000101160001000000000000⟩) (includeChild 48 n08807 (includeChild 65 n08829 (includeChild 66 n08838 (includeChild 68 n08846 (includeChild 72 n08847 (includeChild 80 n08851 (includeChild 96 n08853 (noneLeft _)))))))) (by decide +kernel)
theorem n08856 : Solved ⟨8,0x424130211412110f,2,0x1000101100000000000000000⟩ :=
  smaller 0x54763210 0x5643210 5 (by decide +kernel)
theorem n08857 : Solved ⟨8,0x444130211412110f,2,0x1000101000000000000000000⟩ :=
  smaller 0x54763210 0x5643210 5 (by decide +kernel)
theorem n08858 : Solved ⟨8,0x484130211412110f,2,0x1000100000000000000000000⟩ :=
  smaller 0x54763210 0x5643210 5 (by decide +kernel)
theorem n08859 : Solved ⟨8,0x504130211412110f,2,0x1000000000000000000000000⟩ :=
  overfull 4 (by decide +kernel)
theorem n08860 : Solved ⟨8,0x604130211412110f,2,0x0⟩ :=
  fork (s:=⟨8,0x604130211412110f,2,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n08855 : Solved ⟨7,0x4130211412110f,3,0x1000101140000000000000000⟩ :=
  fork (s:=⟨7,0x4130211412110f,3,0x1000101140000000000000000⟩) (includeChild 66 n08856 (includeChild 68 n08857 (includeChild 72 n08858 (includeChild 80 n08859 (includeChild 96 n08860 (noneLeft _)))))) (by decide +kernel)
theorem n08862 : Solved ⟨8,0x444230211412110f,2,0x1000101000000000000000000⟩ :=
  smaller 0x54763120 0x5643201 5 (by decide +kernel)
theorem n08863 : Solved ⟨8,0x484230211412110f,2,0x1000100000000000000000000⟩ :=
  smaller 0x54763120 0x5643201 5 (by decide +kernel)
theorem n08864 : Solved ⟨8,0x504230211412110f,2,0x1000000000000000000000000⟩ :=
  overfull 4 (by decide +kernel)
theorem n08865 : Solved ⟨8,0x604230211412110f,2,0x0⟩ :=
  fork (s:=⟨8,0x604230211412110f,2,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n08861 : Solved ⟨7,0x4230211412110f,3,0x1000101100000000000000000⟩ :=
  fork (s:=⟨7,0x4230211412110f,3,0x1000101100000000000000000⟩) (includeChild 68 n08862 (includeChild 72 n08863 (includeChild 80 n08864 (includeChild 96 n08865 (noneLeft _))))) (by decide +kernel)
theorem n08866 : Solved ⟨7,0x4430211412110f,3,0x1000101000000000000000000⟩ :=
  smaller 0x6542310 0x6543120 6 (by decide +kernel)
theorem n08868 : Solved ⟨8,0x504830211412110f,2,0x1000000000000000000000000⟩ :=
  overfull 4 (by decide +kernel)
theorem n08869 : Solved ⟨8,0x604830211412110f,2,0x0⟩ :=
  fork (s:=⟨8,0x604830211412110f,2,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n08867 : Solved ⟨7,0x4830211412110f,3,0x1000100000000000000000000⟩ :=
  fork (s:=⟨7,0x4830211412110f,3,0x1000100000000000000000000⟩) (includeChild 80 n08868 (includeChild 96 n08869 (noneLeft _))) (by decide +kernel)
theorem n08870 : Solved ⟨7,0x5030211412110f,3,0x1000000000000000000000000⟩ :=
  overfull 4 (by decide +kernel)
theorem n08871 : Solved ⟨7,0x6030211412110f,3,0x0⟩ :=
  fork (s:=⟨7,0x6030211412110f,3,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n08854 : Solved ⟨6,0x30211412110f,4,0x1000101160000000000000000⟩ :=
  fork (s:=⟨6,0x30211412110f,4,0x1000101160000000000000000⟩) (includeChild 65 n08855 (includeChild 66 n08861 (includeChild 68 n08866 (includeChild 72 n08867 (includeChild 80 n08870 (includeChild 96 n08871 (noneLeft _))))))) (by decide +kernel)
theorem n08873 : Solved ⟨7,0x4241211412110f,3,0x1000101100000000000000000⟩ :=
  smaller 0x4653210 0x5643210 5 (by decide +kernel)
theorem n08874 : Solved ⟨7,0x4441211412110f,3,0x1000101000000000000000000⟩ :=
  smaller 0x4653210 0x5643210 5 (by decide +kernel)
theorem n08875 : Solved ⟨7,0x4841211412110f,3,0x1000100000000000000000000⟩ :=
  smaller 0x4653210 0x5643210 5 (by decide +kernel)
theorem n08876 : Solved ⟨7,0x5041211412110f,3,0x1000000000000000000000000⟩ :=
  smaller 0x4653210 0x5643210 5 (by decide +kernel)
theorem n08877 : Solved ⟨7,0x6041211412110f,3,0x0⟩ :=
  fork (s:=⟨7,0x6041211412110f,3,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n08872 : Solved ⟨6,0x41211412110f,4,0x1000101140000000000000000⟩ :=
  fork (s:=⟨6,0x41211412110f,4,0x1000101140000000000000000⟩) (includeChild 66 n08873 (includeChild 68 n08874 (includeChild 72 n08875 (includeChild 80 n08876 (includeChild 96 n08877 (noneLeft _)))))) (by decide +kernel)
theorem n08879 : Solved ⟨7,0x4442211412110f,3,0x1000101000000000000000000⟩ :=
  smaller 0x4653120 0x5643201 5 (by decide +kernel)
theorem n08880 : Solved ⟨7,0x4842211412110f,3,0x1000100000000000000000000⟩ :=
  smaller 0x4653120 0x5643201 5 (by decide +kernel)
theorem n08881 : Solved ⟨7,0x5042211412110f,3,0x1000000000000000000000000⟩ :=
  smaller 0x4653120 0x5643201 5 (by decide +kernel)
theorem n08882 : Solved ⟨7,0x6042211412110f,3,0x0⟩ :=
  fork (s:=⟨7,0x6042211412110f,3,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n08878 : Solved ⟨6,0x42211412110f,4,0x1000101100000000000000000⟩ :=
  fork (s:=⟨6,0x42211412110f,4,0x1000101100000000000000000⟩) (includeChild 68 n08879 (includeChild 72 n08880 (includeChild 80 n08881 (includeChild 96 n08882 (noneLeft _))))) (by decide +kernel)
theorem n08883 : Solved ⟨6,0x44211412110f,4,0x1000101000000000000000000⟩ :=
  smaller 0x542310 0x6543120 5 (by decide +kernel)
theorem n08886 : Solved ⟨8,0x605048211412110f,2,0x0⟩ :=
  fork (s:=⟨8,0x605048211412110f,2,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n08885 : Solved ⟨7,0x5048211412110f,3,0x1000000000000000000000000⟩ :=
  fork (s:=⟨7,0x5048211412110f,3,0x1000000000000000000000000⟩) (includeChild 96 n08886 (noneLeft _)) (by decide +kernel)
theorem n08887 : Solved ⟨7,0x6048211412110f,3,0x0⟩ :=
  fork (s:=⟨7,0x6048211412110f,3,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n08884 : Solved ⟨6,0x48211412110f,4,0x1000100000000000000000000⟩ :=
  fork (s:=⟨6,0x48211412110f,4,0x1000100000000000000000000⟩) (includeChild 80 n08885 (includeChild 96 n08887 (noneLeft _))) (by decide +kernel)
theorem n08889 : Solved ⟨7,0x6050211412110f,3,0x0⟩ :=
  fork (s:=⟨7,0x6050211412110f,3,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n08888 : Solved ⟨6,0x50211412110f,4,0x1000000000000000000000000⟩ :=
  fork (s:=⟨6,0x50211412110f,4,0x1000000000000000000000000⟩) (includeChild 96 n08889 (noneLeft _)) (by decide +kernel)
theorem n08890 : Solved ⟨6,0x60211412110f,4,0x0⟩ :=
  fork (s:=⟨6,0x60211412110f,4,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n08662 : Solved ⟨5,0x211412110f,5,0x1000101160001011400000000⟩ :=
  fork (s:=⟨5,0x211412110f,5,0x1000101160001011400000000⟩) (includeChild 34 n08663 (includeChild 36 n08805 (includeChild 40 n08806 (includeChild 48 n08854 (includeChild 65 n08872 (includeChild 66 n08878 (includeChild 68 n08883 (includeChild 72 n08884 (includeChild 80 n08888 (includeChild 96 n08890 (noneLeft _))))))))))) (by decide +kernel)
theorem n08891 : Solved ⟨5,0x221412110f,5,0x1000101160001011000000000⟩ :=
  smaller 0x43120 0x6543201 4 (by decide +kernel)
theorem n08892 : Solved ⟨5,0x241412110f,5,0x1000101160001010000000000⟩ :=
  smaller 0x42310 0x6543120 4 (by decide +kernel)
theorem n08895 : Solved ⟨7,0x4130281412110f,3,0x1000101140000000000000000⟩ :=
  smaller 0x5463210 0x5643210 4 (by decide +kernel)
theorem n08896 : Solved ⟨7,0x4230281412110f,3,0x1000101100000000000000000⟩ :=
  smaller 0x5463210 0x5643210 4 (by decide +kernel)
theorem n08897 : Solved ⟨7,0x4430281412110f,3,0x1000101000000000000000000⟩ :=
  smaller 0x5463210 0x5643210 4 (by decide +kernel)
theorem n08899 : Solved ⟨8,0x504830281412110f,2,0x1000000000000000000000000⟩ :=
  overfull 4 (by decide +kernel)
theorem n08900 : Solved ⟨8,0x604830281412110f,2,0x0⟩ :=
  fork (s:=⟨8,0x604830281412110f,2,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n08898 : Solved ⟨7,0x4830281412110f,3,0x1000100000000000000000000⟩ :=
  fork (s:=⟨7,0x4830281412110f,3,0x1000100000000000000000000⟩) (includeChild 80 n08899 (includeChild 96 n08900 (noneLeft _))) (by decide +kernel)
theorem n08901 : Solved ⟨7,0x5030281412110f,3,0x1000000000000000000000000⟩ :=
  overfull 4 (by decide +kernel)
theorem n08902 : Solved ⟨7,0x6030281412110f,3,0x0⟩ :=
  fork (s:=⟨7,0x6030281412110f,3,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n08894 : Solved ⟨6,0x30281412110f,4,0x1000101160000000000000000⟩ :=
  fork (s:=⟨6,0x30281412110f,4,0x1000101160000000000000000⟩) (includeChild 65 n08895 (includeChild 66 n08896 (includeChild 68 n08897 (includeChild 72 n08898 (includeChild 80 n08901 (includeChild 96 n08902 (noneLeft _))))))) (by decide +kernel)
theorem n08903 : Solved ⟨6,0x41281412110f,4,0x1000101140000000000000000⟩ :=
  smaller 0x453210 0x5643210 4 (by decide +kernel)
theorem n08904 : Solved ⟨6,0x42281412110f,4,0x1000101100000000000000000⟩ :=
  smaller 0x453210 0x5643210 4 (by decide +kernel)
theorem n08905 : Solved ⟨6,0x44281412110f,4,0x1000101000000000000000000⟩ :=
  smaller 0x453210 0x5643210 4 (by decide +kernel)
theorem n08907 : Solved ⟨7,0x5048281412110f,3,0x1000000000000000000000000⟩ :=
  smaller 0x4653210 0x5643210 5 (by decide +kernel)
theorem n08908 : Solved ⟨7,0x6048281412110f,3,0x0⟩ :=
  fork (s:=⟨7,0x6048281412110f,3,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n08906 : Solved ⟨6,0x48281412110f,4,0x1000100000000000000000000⟩ :=
  fork (s:=⟨6,0x48281412110f,4,0x1000100000000000000000000⟩) (includeChild 80 n08907 (includeChild 96 n08908 (noneLeft _))) (by decide +kernel)
theorem n08910 : Solved ⟨7,0x6050281412110f,3,0x0⟩ :=
  fork (s:=⟨7,0x6050281412110f,3,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n08909 : Solved ⟨6,0x50281412110f,4,0x1000000000000000000000000⟩ :=
  fork (s:=⟨6,0x50281412110f,4,0x1000000000000000000000000⟩) (includeChild 96 n08910 (noneLeft _)) (by decide +kernel)
theorem n08911 : Solved ⟨6,0x60281412110f,4,0x0⟩ :=
  fork (s:=⟨6,0x60281412110f,4,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n08893 : Solved ⟨5,0x281412110f,5,0x1000101160001000000000000⟩ :=
  fork (s:=⟨5,0x281412110f,5,0x1000101160001000000000000⟩) (includeChild 48 n08894 (includeChild 65 n08903 (includeChild 66 n08904 (includeChild 68 n08905 (includeChild 72 n08906 (includeChild 80 n08909 (includeChild 96 n08911 (noneLeft _)))))))) (by decide +kernel)
theorem n08913 : Solved ⟨6,0x41301412110f,4,0x1000101140000000000000000⟩ :=
  smaller 0x453210 0x5643210 4 (by decide +kernel)
theorem n08914 : Solved ⟨6,0x42301412110f,4,0x1000101100000000000000000⟩ :=
  smaller 0x453210 0x5643210 4 (by decide +kernel)
theorem n08915 : Solved ⟨6,0x44301412110f,4,0x1000101000000000000000000⟩ :=
  smaller 0x453210 0x5643210 4 (by decide +kernel)
theorem n08916 : Solved ⟨6,0x48301412110f,4,0x1000100000000000000000000⟩ :=
  smaller 0x453210 0x5643210 4 (by decide +kernel)
theorem n08917 : Solved ⟨6,0x50301412110f,4,0x1000000000000000000000000⟩ :=
  overfull 4 (by decide +kernel)
theorem n08918 : Solved ⟨6,0x60301412110f,4,0x0⟩ :=
  fork (s:=⟨6,0x60301412110f,4,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n08912 : Solved ⟨5,0x301412110f,5,0x1000101160000000000000000⟩ :=
  fork (s:=⟨5,0x301412110f,5,0x1000101160000000000000000⟩) (includeChild 65 n08913 (includeChild 66 n08914 (includeChild 68 n08915 (includeChild 72 n08916 (includeChild 80 n08917 (includeChild 96 n08918 (noneLeft _))))))) (by decide +kernel)
theorem n08919 : Solved ⟨5,0x411412110f,5,0x1000101140000000000000000⟩ :=
  smaller 0x43210 0x5643210 4 (by decide +kernel)
theorem n08920 : Solved ⟨5,0x421412110f,5,0x1000101100000000000000000⟩ :=
  smaller 0x43210 0x5643210 4 (by decide +kernel)
theorem n08921 : Solved ⟨5,0x441412110f,5,0x1000101000000000000000000⟩ :=
  smaller 0x43210 0x5643210 4 (by decide +kernel)
theorem n08922 : Solved ⟨5,0x481412110f,5,0x1000100000000000000000000⟩ :=
  smaller 0x43210 0x5643210 4 (by decide +kernel)
theorem n08923 : Solved ⟨5,0x501412110f,5,0x1000000000000000000000000⟩ :=
  smaller 0x43210 0x5643210 4 (by decide +kernel)
theorem n08924 : Solved ⟨5,0x601412110f,5,0x0⟩ :=
  fork (s:=⟨5,0x601412110f,5,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n08925 : Solved ⟨4,0x1812110f,6,0x1000101160001011600000000⟩ :=
  smaller 0x3210 0x6542310 3 (by decide +kernel)
theorem n08928 : Solved ⟨6,0x24222112110f,4,0x1000101160001010000000000⟩ :=
  smaller 0x215430 0x6453210 3 (by decide +kernel)
theorem n08929 : Solved ⟨6,0x28222112110f,4,0x1000101160001000000000000⟩ :=
  smaller 0x215430 0x6453210 3 (by decide +kernel)
theorem n08933 : Solved ⟨9,0x44424130222112110f,1,0x1000101000000000000000000⟩ :=
  smaller 0x543876210 0x5643210 5 (by decide +kernel)
theorem n08934 : Solved ⟨9,0x48424130222112110f,1,0x1000100000000000000000000⟩ :=
  smaller 0x543876210 0x5643210 5 (by decide +kernel)
theorem n08936 : Solved ⟨10,0x6050424130222112110f,0,0x0⟩ :=
  identify 1048 0xfedcba8521976430 0x3246510 (by decide +kernel)
theorem n08935 : Solved ⟨9,0x50424130222112110f,1,0x1000000000000000000000000⟩ :=
  fork (s:=⟨9,0x50424130222112110f,1,0x1000000000000000000000000⟩) (includeChild 96 n08936 (noneLeft _)) (by decide +kernel)
theorem n08937 : Solved ⟨9,0x60424130222112110f,1,0x0⟩ :=
  smaller 0x876521430 0x6453210 8 (by decide +kernel)
theorem n08932 : Solved ⟨8,0x424130222112110f,2,0x1000101100000000000000000⟩ :=
  fork (s:=⟨8,0x424130222112110f,2,0x1000101100000000000000000⟩) (includeChild 68 n08933 (includeChild 72 n08934 (includeChild 80 n08935 (includeChild 96 n08937 (noneLeft _))))) (by decide +kernel)
theorem n08939 : Solved ⟨9,0x48444130222112110f,1,0x1000100000000000000000000⟩ :=
  smaller 0x543218760 0x5463120 3 (by decide +kernel)
theorem n08941 : Solved ⟨10,0x6050444130222112110f,0,0x0⟩ :=
  identify 1124 0xfedcba7425938160 0x3215460 (by decide +kernel)
theorem n08940 : Solved ⟨9,0x50444130222112110f,1,0x1000000000000000000000000⟩ :=
  fork (s:=⟨9,0x50444130222112110f,1,0x1000000000000000000000000⟩) (includeChild 96 n08941 (noneLeft _)) (by decide +kernel)
theorem n08942 : Solved ⟨9,0x60444130222112110f,1,0x0⟩ :=
  smaller 0x876521430 0x6453210 8 (by decide +kernel)
theorem n08938 : Solved ⟨8,0x444130222112110f,2,0x1000101000000000000000000⟩ :=
  fork (s:=⟨8,0x444130222112110f,2,0x1000101000000000000000000⟩) (includeChild 72 n08939 (includeChild 80 n08940 (includeChild 96 n08942 (noneLeft _)))) (by decide +kernel)
theorem n08943 : Solved ⟨8,0x484130222112110f,2,0x1000100000000000000000000⟩ :=
  smaller 0x76543210 0x6542310 7 (by decide +kernel)
theorem n08945 : Solved ⟨9,0x60504130222112110f,1,0x0⟩ :=
  fork (s:=⟨9,0x60504130222112110f,1,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n08944 : Solved ⟨8,0x504130222112110f,2,0x1000000000000000000000000⟩ :=
  fork (s:=⟨8,0x504130222112110f,2,0x1000000000000000000000000⟩) (includeChild 96 n08945 (noneLeft _)) (by decide +kernel)
theorem n08946 : Solved ⟨8,0x604130222112110f,2,0x0⟩ :=
  smaller 0x76521430 0x6453210 7 (by decide +kernel)
theorem n08931 : Solved ⟨7,0x4130222112110f,3,0x1000101140000000000000000⟩ :=
  fork (s:=⟨7,0x4130222112110f,3,0x1000101140000000000000000⟩) (includeChild 66 n08932 (includeChild 68 n08938 (includeChild 72 n08943 (includeChild 80 n08944 (includeChild 96 n08946 (noneLeft _)))))) (by decide +kernel)
theorem n08947 : Solved ⟨7,0x4230222112110f,3,0x1000101100000000000000000⟩ :=
  smaller 0x6534120 0x6543201 6 (by decide +kernel)
theorem n08951 : Solved ⟨10,0x6050484430222112110f,0,0x0⟩ :=
  identify 1132 0xfedcba7642315980 0x3210546 (by decide +kernel)
theorem n08950 : Solved ⟨9,0x50484430222112110f,1,0x1000000000000000000000000⟩ :=
  fork (s:=⟨9,0x50484430222112110f,1,0x1000000000000000000000000⟩) (includeChild 96 n08951 (noneLeft _)) (by decide +kernel)
theorem n08952 : Solved ⟨9,0x60484430222112110f,1,0x0⟩ :=
  smaller 0x876521430 0x6453210 8 (by decide +kernel)
theorem n08949 : Solved ⟨8,0x484430222112110f,2,0x1000100000000000000000000⟩ :=
  fork (s:=⟨8,0x484430222112110f,2,0x1000100000000000000000000⟩) (includeChild 80 n08950 (includeChild 96 n08952 (noneLeft _))) (by decide +kernel)
theorem n08954 : Solved ⟨9,0x60504430222112110f,1,0x0⟩ :=
  fork (s:=⟨9,0x60504430222112110f,1,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n08953 : Solved ⟨8,0x504430222112110f,2,0x1000000000000000000000000⟩ :=
  fork (s:=⟨8,0x504430222112110f,2,0x1000000000000000000000000⟩) (includeChild 96 n08954 (noneLeft _)) (by decide +kernel)
theorem n08955 : Solved ⟨8,0x604430222112110f,2,0x0⟩ :=
  smaller 0x76521430 0x6453210 7 (by decide +kernel)
theorem n08948 : Solved ⟨7,0x4430222112110f,3,0x1000101000000000000000000⟩ :=
  fork (s:=⟨7,0x4430222112110f,3,0x1000101000000000000000000⟩) (includeChild 72 n08949 (includeChild 80 n08953 (includeChild 96 n08955 (noneLeft _)))) (by decide +kernel)
theorem n08956 : Solved ⟨7,0x4830222112110f,3,0x1000100000000000000000000⟩ :=
  smaller 0x6543210 0x6542310 6 (by decide +kernel)
theorem n08958 : Solved ⟨8,0x605030222112110f,2,0x0⟩ :=
  fork (s:=⟨8,0x605030222112110f,2,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n08957 : Solved ⟨7,0x5030222112110f,3,0x1000000000000000000000000⟩ :=
  fork (s:=⟨7,0x5030222112110f,3,0x1000000000000000000000000⟩) (includeChild 96 n08958 (noneLeft _)) (by decide +kernel)
theorem n08959 : Solved ⟨7,0x6030222112110f,3,0x0⟩ :=
  smaller 0x6521430 0x6453210 6 (by decide +kernel)
theorem n08930 : Solved ⟨6,0x30222112110f,4,0x1000101160000000000000000⟩ :=
  fork (s:=⟨6,0x30222112110f,4,0x1000101160000000000000000⟩) (includeChild 65 n08931 (includeChild 66 n08947 (includeChild 68 n08948 (includeChild 72 n08956 (includeChild 80 n08957 (includeChild 96 n08959 (noneLeft _))))))) (by decide +kernel)
theorem n08962 : Solved ⟨8,0x444241222112110f,2,0x1000101000000000000000000⟩ :=
  smaller 0x43765210 0x5643210 5 (by decide +kernel)
theorem n08963 : Solved ⟨8,0x484241222112110f,2,0x1000100000000000000000000⟩ :=
  smaller 0x43765210 0x5643210 5 (by decide +kernel)
theorem n08964 : Solved ⟨8,0x504241222112110f,2,0x1000000000000000000000000⟩ :=
  smaller 0x43765210 0x5643210 5 (by decide +kernel)
theorem n08965 : Solved ⟨8,0x604241222112110f,2,0x0⟩ :=
  smaller 0x76521430 0x6453210 7 (by decide +kernel)
theorem n08961 : Solved ⟨7,0x4241222112110f,3,0x1000101100000000000000000⟩ :=
  fork (s:=⟨7,0x4241222112110f,3,0x1000101100000000000000000⟩) (includeChild 68 n08962 (includeChild 72 n08963 (includeChild 80 n08964 (includeChild 96 n08965 (noneLeft _))))) (by decide +kernel)
theorem n08967 : Solved ⟨8,0x484441222112110f,2,0x1000100000000000000000000⟩ :=
  smaller 0x43217650 0x5463120 3 (by decide +kernel)
theorem n08969 : Solved ⟨9,0x60504441222112110f,1,0x0⟩ :=
  fork (s:=⟨9,0x60504441222112110f,1,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n08968 : Solved ⟨8,0x504441222112110f,2,0x1000000000000000000000000⟩ :=
  fork (s:=⟨8,0x504441222112110f,2,0x1000000000000000000000000⟩) (includeChild 96 n08969 (noneLeft _)) (by decide +kernel)
theorem n08970 : Solved ⟨8,0x604441222112110f,2,0x0⟩ :=
  smaller 0x76521430 0x6453210 7 (by decide +kernel)
theorem n08966 : Solved ⟨7,0x4441222112110f,3,0x1000101000000000000000000⟩ :=
  fork (s:=⟨7,0x4441222112110f,3,0x1000101000000000000000000⟩) (includeChild 72 n08967 (includeChild 80 n08968 (includeChild 96 n08970 (noneLeft _)))) (by decide +kernel)
theorem n08971 : Solved ⟨7,0x4841222112110f,3,0x1000100000000000000000000⟩ :=
  smaller 0x6543210 0x6542310 6 (by decide +kernel)
theorem n08973 : Solved ⟨8,0x605041222112110f,2,0x0⟩ :=
  fork (s:=⟨8,0x605041222112110f,2,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n08972 : Solved ⟨7,0x5041222112110f,3,0x1000000000000000000000000⟩ :=
  fork (s:=⟨7,0x5041222112110f,3,0x1000000000000000000000000⟩) (includeChild 96 n08973 (noneLeft _)) (by decide +kernel)
theorem n08974 : Solved ⟨7,0x6041222112110f,3,0x0⟩ :=
  smaller 0x6521430 0x6453210 6 (by decide +kernel)
theorem n08960 : Solved ⟨6,0x41222112110f,4,0x1000101140000000000000000⟩ :=
  fork (s:=⟨6,0x41222112110f,4,0x1000101140000000000000000⟩) (includeChild 66 n08961 (includeChild 68 n08966 (includeChild 72 n08971 (includeChild 80 n08972 (includeChild 96 n08974 (noneLeft _)))))) (by decide +kernel)
theorem n08975 : Solved ⟨6,0x42222112110f,4,0x1000101100000000000000000⟩ :=
  smaller 0x534120 0x6543201 5 (by decide +kernel)
theorem n08979 : Solved ⟨9,0x60504844222112110f,1,0x0⟩ :=
  fork (s:=⟨9,0x60504844222112110f,1,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n08978 : Solved ⟨8,0x504844222112110f,2,0x1000000000000000000000000⟩ :=
  fork (s:=⟨8,0x504844222112110f,2,0x1000000000000000000000000⟩) (includeChild 96 n08979 (noneLeft _)) (by decide +kernel)
theorem n08980 : Solved ⟨8,0x604844222112110f,2,0x0⟩ :=
  smaller 0x76521430 0x6453210 7 (by decide +kernel)
theorem n08977 : Solved ⟨7,0x4844222112110f,3,0x1000100000000000000000000⟩ :=
  fork (s:=⟨7,0x4844222112110f,3,0x1000100000000000000000000⟩) (includeChild 80 n08978 (includeChild 96 n08980 (noneLeft _))) (by decide +kernel)
theorem n08982 : Solved ⟨8,0x605044222112110f,2,0x0⟩ :=
  fork (s:=⟨8,0x605044222112110f,2,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n08981 : Solved ⟨7,0x5044222112110f,3,0x1000000000000000000000000⟩ :=
  fork (s:=⟨7,0x5044222112110f,3,0x1000000000000000000000000⟩) (includeChild 96 n08982 (noneLeft _)) (by decide +kernel)
theorem n08983 : Solved ⟨7,0x6044222112110f,3,0x0⟩ :=
  smaller 0x6521430 0x6453210 6 (by decide +kernel)
theorem n08976 : Solved ⟨6,0x44222112110f,4,0x1000101000000000000000000⟩ :=
  fork (s:=⟨6,0x44222112110f,4,0x1000101000000000000000000⟩) (includeChild 72 n08977 (includeChild 80 n08981 (includeChild 96 n08983 (noneLeft _)))) (by decide +kernel)
theorem n08984 : Solved ⟨6,0x48222112110f,4,0x1000100000000000000000000⟩ :=
  smaller 0x543210 0x6542310 5 (by decide +kernel)
theorem n08986 : Solved ⟨7,0x6050222112110f,3,0x0⟩ :=
  fork (s:=⟨7,0x6050222112110f,3,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n08985 : Solved ⟨6,0x50222112110f,4,0x1000000000000000000000000⟩ :=
  fork (s:=⟨6,0x50222112110f,4,0x1000000000000000000000000⟩) (includeChild 96 n08986 (noneLeft _)) (by decide +kernel)
theorem n08987 : Solved ⟨6,0x60222112110f,4,0x0⟩ :=
  smaller 0x521430 0x6453210 5 (by decide +kernel)
theorem n08927 : Solved ⟨5,0x222112110f,5,0x1000101160001011000000000⟩ :=
  fork (s:=⟨5,0x222112110f,5,0x1000101160001011000000000⟩) (includeChild 36 n08928 (includeChild 40 n08929 (includeChild 48 n08930 (includeChild 65 n08960 (includeChild 66 n08975 (includeChild 68 n08976 (includeChild 72 n08984 (includeChild 80 n08985 (includeChild 96 n08987 (noneLeft _)))))))))) (by decide +kernel)
theorem n08989 : Solved ⟨6,0x28242112110f,4,0x1000101160001000000000000⟩ :=
  smaller 0x215430 0x6453120 3 (by decide +kernel)
theorem n08992 : Solved ⟨8,0x424130242112110f,2,0x1000101100000000000000000⟩ :=
  smaller 0x54376210 0x5643210 4 (by decide +kernel)
theorem n08993 : Solved ⟨8,0x444130242112110f,2,0x1000101000000000000000000⟩ :=
  smaller 0x76521430 0x6453120 7 (by decide +kernel)
theorem n08996 : Solved ⟨10,0x6050484130242112110f,0,0x0⟩ :=
  identify 1126 0xfedcba7425819360 0x3214560 (by decide +kernel)
theorem n08995 : Solved ⟨9,0x50484130242112110f,1,0x1000000000000000000000000⟩ :=
  fork (s:=⟨9,0x50484130242112110f,1,0x1000000000000000000000000⟩) (includeChild 96 n08996 (noneLeft _)) (by decide +kernel)
theorem n08997 : Solved ⟨9,0x60484130242112110f,1,0x0⟩ :=
  smaller 0x876521430 0x6453120 8 (by decide +kernel)
theorem n08994 : Solved ⟨8,0x484130242112110f,2,0x1000100000000000000000000⟩ :=
  fork (s:=⟨8,0x484130242112110f,2,0x1000100000000000000000000⟩) (includeChild 80 n08995 (includeChild 96 n08997 (noneLeft _))) (by decide +kernel)
theorem n08999 : Solved ⟨9,0x60504130242112110f,1,0x0⟩ :=
  fork (s:=⟨9,0x60504130242112110f,1,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n08998 : Solved ⟨8,0x504130242112110f,2,0x1000000000000000000000000⟩ :=
  fork (s:=⟨8,0x504130242112110f,2,0x1000000000000000000000000⟩) (includeChild 96 n08999 (noneLeft _)) (by decide +kernel)
theorem n09000 : Solved ⟨8,0x604130242112110f,2,0x0⟩ :=
  smaller 0x76521430 0x6453120 7 (by decide +kernel)
theorem n08991 : Solved ⟨7,0x4130242112110f,3,0x1000101140000000000000000⟩ :=
  fork (s:=⟨7,0x4130242112110f,3,0x1000101140000000000000000⟩) (includeChild 66 n08992 (includeChild 68 n08993 (includeChild 72 n08994 (includeChild 80 n08998 (includeChild 96 n09000 (noneLeft _)))))) (by decide +kernel)
theorem n09003 : Solved ⟨9,0x48444230242112110f,1,0x1000100000000000000000000⟩ :=
  smaller 0x543876120 0x5643201 5 (by decide +kernel)
theorem n09005 : Solved ⟨10,0x6050444230242112110f,0,0x0⟩ :=
  identify 1131 0xfedcba4726135890 0x3210456 (by decide +kernel)
theorem n09004 : Solved ⟨9,0x50444230242112110f,1,0x1000000000000000000000000⟩ :=
  fork (s:=⟨9,0x50444230242112110f,1,0x1000000000000000000000000⟩) (includeChild 96 n09005 (noneLeft _)) (by decide +kernel)
theorem n09006 : Solved ⟨9,0x60444230242112110f,1,0x0⟩ :=
  smaller 0x867521430 0x6453120 8 (by decide +kernel)
theorem n09002 : Solved ⟨8,0x444230242112110f,2,0x1000101000000000000000000⟩ :=
  fork (s:=⟨8,0x444230242112110f,2,0x1000101000000000000000000⟩) (includeChild 72 n09003 (includeChild 80 n09004 (includeChild 96 n09006 (noneLeft _)))) (by decide +kernel)
theorem n09009 : Solved ⟨10,0x6050484230242112110f,0,0x0⟩ :=
  identify 1133 0xfedcba7426135890 0x3210456 (by decide +kernel)
theorem n09008 : Solved ⟨9,0x50484230242112110f,1,0x1000000000000000000000000⟩ :=
  fork (s:=⟨9,0x50484230242112110f,1,0x1000000000000000000000000⟩) (includeChild 96 n09009 (noneLeft _)) (by decide +kernel)
theorem n09010 : Solved ⟨9,0x60484230242112110f,1,0x0⟩ :=
  fork (s:=⟨9,0x60484230242112110f,1,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n09007 : Solved ⟨8,0x484230242112110f,2,0x1000100000000000000000000⟩ :=
  fork (s:=⟨8,0x484230242112110f,2,0x1000100000000000000000000⟩) (includeChild 80 n09008 (includeChild 96 n09010 (noneLeft _))) (by decide +kernel)
theorem n09012 : Solved ⟨9,0x60504230242112110f,1,0x0⟩ :=
  fork (s:=⟨9,0x60504230242112110f,1,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n09011 : Solved ⟨8,0x504230242112110f,2,0x1000000000000000000000000⟩ :=
  fork (s:=⟨8,0x504230242112110f,2,0x1000000000000000000000000⟩) (includeChild 96 n09012 (noneLeft _)) (by decide +kernel)
theorem n09013 : Solved ⟨8,0x604230242112110f,2,0x0⟩ :=
  fork (s:=⟨8,0x604230242112110f,2,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n09001 : Solved ⟨7,0x4230242112110f,3,0x1000101100000000000000000⟩ :=
  fork (s:=⟨7,0x4230242112110f,3,0x1000101100000000000000000⟩) (includeChild 68 n09002 (includeChild 72 n09007 (includeChild 80 n09011 (includeChild 96 n09013 (noneLeft _))))) (by decide +kernel)
theorem n09014 : Solved ⟨7,0x4430242112110f,3,0x1000101000000000000000000⟩ :=
  smaller 0x6521430 0x6453120 6 (by decide +kernel)
theorem n09017 : Solved ⟨9,0x60504830242112110f,1,0x0⟩ :=
  fork (s:=⟨9,0x60504830242112110f,1,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n09016 : Solved ⟨8,0x504830242112110f,2,0x1000000000000000000000000⟩ :=
  fork (s:=⟨8,0x504830242112110f,2,0x1000000000000000000000000⟩) (includeChild 96 n09017 (noneLeft _)) (by decide +kernel)
theorem n09018 : Solved ⟨8,0x604830242112110f,2,0x0⟩ :=
  smaller 0x76521430 0x6453120 7 (by decide +kernel)
theorem n09015 : Solved ⟨7,0x4830242112110f,3,0x1000100000000000000000000⟩ :=
  fork (s:=⟨7,0x4830242112110f,3,0x1000100000000000000000000⟩) (includeChild 80 n09016 (includeChild 96 n09018 (noneLeft _))) (by decide +kernel)
theorem n09020 : Solved ⟨8,0x605030242112110f,2,0x0⟩ :=
  fork (s:=⟨8,0x605030242112110f,2,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n09019 : Solved ⟨7,0x5030242112110f,3,0x1000000000000000000000000⟩ :=
  fork (s:=⟨7,0x5030242112110f,3,0x1000000000000000000000000⟩) (includeChild 96 n09020 (noneLeft _)) (by decide +kernel)
theorem n09021 : Solved ⟨7,0x6030242112110f,3,0x0⟩ :=
  smaller 0x6521430 0x6453120 6 (by decide +kernel)
theorem n08990 : Solved ⟨6,0x30242112110f,4,0x1000101160000000000000000⟩ :=
  fork (s:=⟨6,0x30242112110f,4,0x1000101160000000000000000⟩) (includeChild 65 n08991 (includeChild 66 n09001 (includeChild 68 n09014 (includeChild 72 n09015 (includeChild 80 n09019 (includeChild 96 n09021 (noneLeft _))))))) (by decide +kernel)
theorem n09023 : Solved ⟨7,0x4241242112110f,3,0x1000101100000000000000000⟩ :=
  smaller 0x4365210 0x5643210 4 (by decide +kernel)
theorem n09024 : Solved ⟨7,0x4441242112110f,3,0x1000101000000000000000000⟩ :=
  smaller 0x6521430 0x6453120 6 (by decide +kernel)
theorem n09026 : Solved ⟨8,0x504841242112110f,2,0x1000000000000000000000000⟩ :=
  smaller 0x43765210 0x5642310 5 (by decide +kernel)
theorem n09027 : Solved ⟨8,0x604841242112110f,2,0x0⟩ :=
  smaller 0x76521430 0x6453120 7 (by decide +kernel)
theorem n09025 : Solved ⟨7,0x4841242112110f,3,0x1000100000000000000000000⟩ :=
  fork (s:=⟨7,0x4841242112110f,3,0x1000100000000000000000000⟩) (includeChild 80 n09026 (includeChild 96 n09027 (noneLeft _))) (by decide +kernel)
theorem n09029 : Solved ⟨8,0x605041242112110f,2,0x0⟩ :=
  fork (s:=⟨8,0x605041242112110f,2,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n09028 : Solved ⟨7,0x5041242112110f,3,0x1000000000000000000000000⟩ :=
  fork (s:=⟨7,0x5041242112110f,3,0x1000000000000000000000000⟩) (includeChild 96 n09029 (noneLeft _)) (by decide +kernel)
theorem n09030 : Solved ⟨7,0x6041242112110f,3,0x0⟩ :=
  smaller 0x6521430 0x6453120 6 (by decide +kernel)
theorem n09022 : Solved ⟨6,0x41242112110f,4,0x1000101140000000000000000⟩ :=
  fork (s:=⟨6,0x41242112110f,4,0x1000101140000000000000000⟩) (includeChild 66 n09023 (includeChild 68 n09024 (includeChild 72 n09025 (includeChild 80 n09028 (includeChild 96 n09030 (noneLeft _)))))) (by decide +kernel)
theorem n09033 : Solved ⟨8,0x484442242112110f,2,0x1000100000000000000000000⟩ :=
  smaller 0x43765120 0x5643201 5 (by decide +kernel)
theorem n09034 : Solved ⟨8,0x504442242112110f,2,0x1000000000000000000000000⟩ :=
  smaller 0x43765120 0x5643201 5 (by decide +kernel)
theorem n09035 : Solved ⟨8,0x604442242112110f,2,0x0⟩ :=
  smaller 0x75621430 0x6453120 7 (by decide +kernel)
theorem n09032 : Solved ⟨7,0x4442242112110f,3,0x1000101000000000000000000⟩ :=
  fork (s:=⟨7,0x4442242112110f,3,0x1000101000000000000000000⟩) (includeChild 72 n09033 (includeChild 80 n09034 (includeChild 96 n09035 (noneLeft _)))) (by decide +kernel)
theorem n09037 : Solved ⟨8,0x504842242112110f,2,0x1000000000000000000000000⟩ :=
  smaller 0x43765120 0x5642301 5 (by decide +kernel)
theorem n09038 : Solved ⟨8,0x604842242112110f,2,0x0⟩ :=
  fork (s:=⟨8,0x604842242112110f,2,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n09036 : Solved ⟨7,0x4842242112110f,3,0x1000100000000000000000000⟩ :=
  fork (s:=⟨7,0x4842242112110f,3,0x1000100000000000000000000⟩) (includeChild 80 n09037 (includeChild 96 n09038 (noneLeft _))) (by decide +kernel)
theorem n09040 : Solved ⟨8,0x605042242112110f,2,0x0⟩ :=
  fork (s:=⟨8,0x605042242112110f,2,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n09039 : Solved ⟨7,0x5042242112110f,3,0x1000000000000000000000000⟩ :=
  fork (s:=⟨7,0x5042242112110f,3,0x1000000000000000000000000⟩) (includeChild 96 n09040 (noneLeft _)) (by decide +kernel)
theorem n09041 : Solved ⟨7,0x6042242112110f,3,0x0⟩ :=
  fork (s:=⟨7,0x6042242112110f,3,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n09031 : Solved ⟨6,0x42242112110f,4,0x1000101100000000000000000⟩ :=
  fork (s:=⟨6,0x42242112110f,4,0x1000101100000000000000000⟩) (includeChild 68 n09032 (includeChild 72 n09036 (includeChild 80 n09039 (includeChild 96 n09041 (noneLeft _))))) (by decide +kernel)
theorem n09042 : Solved ⟨6,0x44242112110f,4,0x1000101000000000000000000⟩ :=
  smaller 0x521430 0x6453120 5 (by decide +kernel)
theorem n09045 : Solved ⟨8,0x605048242112110f,2,0x0⟩ :=
  fork (s:=⟨8,0x605048242112110f,2,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n09044 : Solved ⟨7,0x5048242112110f,3,0x1000000000000000000000000⟩ :=
  fork (s:=⟨7,0x5048242112110f,3,0x1000000000000000000000000⟩) (includeChild 96 n09045 (noneLeft _)) (by decide +kernel)
theorem n09046 : Solved ⟨7,0x6048242112110f,3,0x0⟩ :=
  smaller 0x6521430 0x6453120 6 (by decide +kernel)
theorem n09043 : Solved ⟨6,0x48242112110f,4,0x1000100000000000000000000⟩ :=
  fork (s:=⟨6,0x48242112110f,4,0x1000100000000000000000000⟩) (includeChild 80 n09044 (includeChild 96 n09046 (noneLeft _))) (by decide +kernel)
theorem n09048 : Solved ⟨7,0x6050242112110f,3,0x0⟩ :=
  fork (s:=⟨7,0x6050242112110f,3,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n09047 : Solved ⟨6,0x50242112110f,4,0x1000000000000000000000000⟩ :=
  fork (s:=⟨6,0x50242112110f,4,0x1000000000000000000000000⟩) (includeChild 96 n09048 (noneLeft _)) (by decide +kernel)
theorem n09049 : Solved ⟨6,0x60242112110f,4,0x0⟩ :=
  smaller 0x521430 0x6453120 5 (by decide +kernel)
theorem n08988 : Solved ⟨5,0x242112110f,5,0x1000101160001010000000000⟩ :=
  fork (s:=⟨5,0x242112110f,5,0x1000101160001010000000000⟩) (includeChild 40 n08989 (includeChild 48 n08990 (includeChild 65 n09022 (includeChild 66 n09031 (includeChild 68 n09042 (includeChild 72 n09043 (includeChild 80 n09047 (includeChild 96 n09049 (noneLeft _))))))))) (by decide +kernel)
theorem n09050 : Solved ⟨5,0x282112110f,5,0x1000101160001000000000000⟩ :=
  smaller 0x43210 0x6542310 4 (by decide +kernel)
theorem n09053 : Solved ⟨7,0x4241302112110f,3,0x1000101100000000000000000⟩ :=
  smaller 0x4365210 0x5643210 4 (by decide +kernel)
theorem n09054 : Solved ⟨7,0x4441302112110f,3,0x1000101000000000000000000⟩ :=
  smaller 0x4365210 0x5643210 4 (by decide +kernel)
theorem n09055 : Solved ⟨7,0x4841302112110f,3,0x1000100000000000000000000⟩ :=
  smaller 0x4365210 0x5643210 4 (by decide +kernel)
theorem n09057 : Solved ⟨8,0x605041302112110f,2,0x0⟩ :=
  fork (s:=⟨8,0x605041302112110f,2,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n09056 : Solved ⟨7,0x5041302112110f,3,0x1000000000000000000000000⟩ :=
  fork (s:=⟨7,0x5041302112110f,3,0x1000000000000000000000000⟩) (includeChild 96 n09057 (noneLeft _)) (by decide +kernel)
theorem n09058 : Solved ⟨7,0x6041302112110f,3,0x0⟩ :=
  fork (s:=⟨7,0x6041302112110f,3,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n09052 : Solved ⟨6,0x41302112110f,4,0x1000101140000000000000000⟩ :=
  fork (s:=⟨6,0x41302112110f,4,0x1000101140000000000000000⟩) (includeChild 66 n09053 (includeChild 68 n09054 (includeChild 72 n09055 (includeChild 80 n09056 (includeChild 96 n09058 (noneLeft _)))))) (by decide +kernel)
theorem n09060 : Solved ⟨7,0x4442302112110f,3,0x1000101000000000000000000⟩ :=
  smaller 0x4365120 0x5643201 4 (by decide +kernel)
theorem n09061 : Solved ⟨7,0x4842302112110f,3,0x1000100000000000000000000⟩ :=
  smaller 0x6543210 0x6542310 6 (by decide +kernel)
theorem n09063 : Solved ⟨8,0x605042302112110f,2,0x0⟩ :=
  fork (s:=⟨8,0x605042302112110f,2,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n09062 : Solved ⟨7,0x5042302112110f,3,0x1000000000000000000000000⟩ :=
  fork (s:=⟨7,0x5042302112110f,3,0x1000000000000000000000000⟩) (includeChild 96 n09063 (noneLeft _)) (by decide +kernel)
theorem n09064 : Solved ⟨7,0x6042302112110f,3,0x0⟩ :=
  fork (s:=⟨7,0x6042302112110f,3,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n09059 : Solved ⟨6,0x42302112110f,4,0x1000101100000000000000000⟩ :=
  fork (s:=⟨6,0x42302112110f,4,0x1000101100000000000000000⟩) (includeChild 68 n09060 (includeChild 72 n09061 (includeChild 80 n09062 (includeChild 96 n09064 (noneLeft _))))) (by decide +kernel)
theorem n09068 : Solved ⟨9,0x60504844302112110f,1,0x0⟩ :=
  fork (s:=⟨9,0x60504844302112110f,1,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n09067 : Solved ⟨8,0x504844302112110f,2,0x1000000000000000000000000⟩ :=
  fork (s:=⟨8,0x504844302112110f,2,0x1000000000000000000000000⟩) (includeChild 96 n09068 (noneLeft _)) (by decide +kernel)
theorem n09069 : Solved ⟨8,0x604844302112110f,2,0x0⟩ :=
  fork (s:=⟨8,0x604844302112110f,2,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n09066 : Solved ⟨7,0x4844302112110f,3,0x1000100000000000000000000⟩ :=
  fork (s:=⟨7,0x4844302112110f,3,0x1000100000000000000000000⟩) (includeChild 80 n09067 (includeChild 96 n09069 (noneLeft _))) (by decide +kernel)
theorem n09071 : Solved ⟨8,0x605044302112110f,2,0x0⟩ :=
  fork (s:=⟨8,0x605044302112110f,2,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n09070 : Solved ⟨7,0x5044302112110f,3,0x1000000000000000000000000⟩ :=
  fork (s:=⟨7,0x5044302112110f,3,0x1000000000000000000000000⟩) (includeChild 96 n09071 (noneLeft _)) (by decide +kernel)
theorem n09072 : Solved ⟨7,0x6044302112110f,3,0x0⟩ :=
  fork (s:=⟨7,0x6044302112110f,3,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n09065 : Solved ⟨6,0x44302112110f,4,0x1000101000000000000000000⟩ :=
  fork (s:=⟨6,0x44302112110f,4,0x1000101000000000000000000⟩) (includeChild 72 n09066 (includeChild 80 n09070 (includeChild 96 n09072 (noneLeft _)))) (by decide +kernel)
theorem n09073 : Solved ⟨6,0x48302112110f,4,0x1000100000000000000000000⟩ :=
  smaller 0x543210 0x6542310 5 (by decide +kernel)
theorem n09075 : Solved ⟨7,0x6050302112110f,3,0x0⟩ :=
  fork (s:=⟨7,0x6050302112110f,3,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n09074 : Solved ⟨6,0x50302112110f,4,0x1000000000000000000000000⟩ :=
  fork (s:=⟨6,0x50302112110f,4,0x1000000000000000000000000⟩) (includeChild 96 n09075 (noneLeft _)) (by decide +kernel)
theorem n09076 : Solved ⟨6,0x60302112110f,4,0x0⟩ :=
  fork (s:=⟨6,0x60302112110f,4,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n09051 : Solved ⟨5,0x302112110f,5,0x1000101160000000000000000⟩ :=
  fork (s:=⟨5,0x302112110f,5,0x1000101160000000000000000⟩) (includeChild 65 n09052 (includeChild 66 n09059 (includeChild 68 n09065 (includeChild 72 n09073 (includeChild 80 n09074 (includeChild 96 n09076 (noneLeft _))))))) (by decide +kernel)
theorem n09078 : Solved ⟨6,0x42412112110f,4,0x1000101100000000000000000⟩ :=
  smaller 0x354210 0x5643210 4 (by decide +kernel)
theorem n09079 : Solved ⟨6,0x44412112110f,4,0x1000101000000000000000000⟩ :=
  smaller 0x354210 0x5643210 4 (by decide +kernel)
theorem n09080 : Solved ⟨6,0x48412112110f,4,0x1000100000000000000000000⟩ :=
  smaller 0x354210 0x5643210 4 (by decide +kernel)
theorem n09081 : Solved ⟨6,0x50412112110f,4,0x1000000000000000000000000⟩ :=
  smaller 0x354210 0x5643210 4 (by decide +kernel)
theorem n09082 : Solved ⟨6,0x60412112110f,4,0x0⟩ :=
  fork (s:=⟨6,0x60412112110f,4,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n09077 : Solved ⟨5,0x412112110f,5,0x1000101140000000000000000⟩ :=
  fork (s:=⟨5,0x412112110f,5,0x1000101140000000000000000⟩) (includeChild 66 n09078 (includeChild 68 n09079 (includeChild 72 n09080 (includeChild 80 n09081 (includeChild 96 n09082 (noneLeft _)))))) (by decide +kernel)
theorem n09084 : Solved ⟨6,0x44422112110f,4,0x1000101000000000000000000⟩ :=
  smaller 0x354120 0x5643201 4 (by decide +kernel)
theorem n09085 : Solved ⟨6,0x48422112110f,4,0x1000100000000000000000000⟩ :=
  smaller 0x543210 0x6542310 5 (by decide +kernel)
theorem n09086 : Solved ⟨6,0x50422112110f,4,0x1000000000000000000000000⟩ :=
  smaller 0x354120 0x5643201 4 (by decide +kernel)
theorem n09087 : Solved ⟨6,0x60422112110f,4,0x0⟩ :=
  fork (s:=⟨6,0x60422112110f,4,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n09083 : Solved ⟨5,0x422112110f,5,0x1000101100000000000000000⟩ :=
  fork (s:=⟨5,0x422112110f,5,0x1000101100000000000000000⟩) (includeChild 68 n09084 (includeChild 72 n09085 (includeChild 80 n09086 (includeChild 96 n09087 (noneLeft _))))) (by decide +kernel)
theorem n09091 : Solved ⟨8,0x605048442112110f,2,0x0⟩ :=
  fork (s:=⟨8,0x605048442112110f,2,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n09090 : Solved ⟨7,0x5048442112110f,3,0x1000000000000000000000000⟩ :=
  fork (s:=⟨7,0x5048442112110f,3,0x1000000000000000000000000⟩) (includeChild 96 n09091 (noneLeft _)) (by decide +kernel)
theorem n09092 : Solved ⟨7,0x6048442112110f,3,0x0⟩ :=
  fork (s:=⟨7,0x6048442112110f,3,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n09089 : Solved ⟨6,0x48442112110f,4,0x1000100000000000000000000⟩ :=
  fork (s:=⟨6,0x48442112110f,4,0x1000100000000000000000000⟩) (includeChild 80 n09090 (includeChild 96 n09092 (noneLeft _))) (by decide +kernel)
theorem n09094 : Solved ⟨7,0x6050442112110f,3,0x0⟩ :=
  fork (s:=⟨7,0x6050442112110f,3,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n09093 : Solved ⟨6,0x50442112110f,4,0x1000000000000000000000000⟩ :=
  fork (s:=⟨6,0x50442112110f,4,0x1000000000000000000000000⟩) (includeChild 96 n09094 (noneLeft _)) (by decide +kernel)
theorem n09095 : Solved ⟨6,0x60442112110f,4,0x0⟩ :=
  fork (s:=⟨6,0x60442112110f,4,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n09088 : Solved ⟨5,0x442112110f,5,0x1000101000000000000000000⟩ :=
  fork (s:=⟨5,0x442112110f,5,0x1000101000000000000000000⟩) (includeChild 72 n09089 (includeChild 80 n09093 (includeChild 96 n09095 (noneLeft _)))) (by decide +kernel)
theorem n09096 : Solved ⟨5,0x482112110f,5,0x1000100000000000000000000⟩ :=
  smaller 0x43210 0x6542310 4 (by decide +kernel)
theorem n09098 : Solved ⟨6,0x60502112110f,4,0x0⟩ :=
  fork (s:=⟨6,0x60502112110f,4,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n09097 : Solved ⟨5,0x502112110f,5,0x1000000000000000000000000⟩ :=
  fork (s:=⟨5,0x502112110f,5,0x1000000000000000000000000⟩) (includeChild 96 n09098 (noneLeft _)) (by decide +kernel)
theorem n09099 : Solved ⟨5,0x602112110f,5,0x0⟩ :=
  fork (s:=⟨5,0x602112110f,5,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n08926 : Solved ⟨4,0x2112110f,6,0x1000101160001011400000000⟩ :=
  fork (s:=⟨4,0x2112110f,6,0x1000101160001011400000000⟩) (includeChild 34 n08927 (includeChild 36 n08988 (includeChild 40 n09050 (includeChild 48 n09051 (includeChild 65 n09077 (includeChild 66 n09083 (includeChild 68 n09088 (includeChild 72 n09096 (includeChild 80 n09097 (includeChild 96 n09099 (noneLeft _))))))))))) (by decide +kernel)
theorem n09100 : Solved ⟨4,0x2212110f,6,0x1000101160001011000000000⟩ :=
  smaller 0x3120 0x6543201 3 (by decide +kernel)
end Prism.Frontier
end

section
set_option genInjectivity false
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 16384
namespace Prism.Frontier
theorem n09104 : Solved ⟨7,0x4130282412110f,3,0x1000101140000000000000000⟩ :=
  smaller 0x5436210 0x5643210 3 (by decide +kernel)
theorem n09105 : Solved ⟨7,0x4230282412110f,3,0x1000101100000000000000000⟩ :=
  smaller 0x5436210 0x5643210 3 (by decide +kernel)
theorem n09106 : Solved ⟨7,0x4430282412110f,3,0x1000101000000000000000000⟩ :=
  smaller 0x6521430 0x6451032 6 (by decide +kernel)
theorem n09107 : Solved ⟨7,0x4830282412110f,3,0x1000100000000000000000000⟩ :=
  smaller 0x6534210 0x6542310 6 (by decide +kernel)
theorem n09109 : Solved ⟨8,0x605030282412110f,2,0x0⟩ :=
  fork (s:=⟨8,0x605030282412110f,2,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n09108 : Solved ⟨7,0x5030282412110f,3,0x1000000000000000000000000⟩ :=
  fork (s:=⟨7,0x5030282412110f,3,0x1000000000000000000000000⟩) (includeChild 96 n09109 (noneLeft _)) (by decide +kernel)
theorem n09110 : Solved ⟨7,0x6030282412110f,3,0x0⟩ :=
  smaller 0x6521430 0x6451032 6 (by decide +kernel)
theorem n09103 : Solved ⟨6,0x30282412110f,4,0x1000101160000000000000000⟩ :=
  fork (s:=⟨6,0x30282412110f,4,0x1000101160000000000000000⟩) (includeChild 65 n09104 (includeChild 66 n09105 (includeChild 68 n09106 (includeChild 72 n09107 (includeChild 80 n09108 (includeChild 96 n09110 (noneLeft _))))))) (by decide +kernel)
theorem n09111 : Solved ⟨6,0x41282412110f,4,0x1000101140000000000000000⟩ :=
  smaller 0x435210 0x5643210 3 (by decide +kernel)
theorem n09112 : Solved ⟨6,0x42282412110f,4,0x1000101100000000000000000⟩ :=
  smaller 0x435210 0x5643210 3 (by decide +kernel)
theorem n09113 : Solved ⟨6,0x44282412110f,4,0x1000101000000000000000000⟩ :=
  smaller 0x521430 0x6451032 5 (by decide +kernel)
theorem n09114 : Solved ⟨6,0x48282412110f,4,0x1000100000000000000000000⟩ :=
  smaller 0x534210 0x6542310 5 (by decide +kernel)
theorem n09116 : Solved ⟨7,0x6050282412110f,3,0x0⟩ :=
  fork (s:=⟨7,0x6050282412110f,3,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n09115 : Solved ⟨6,0x50282412110f,4,0x1000000000000000000000000⟩ :=
  fork (s:=⟨6,0x50282412110f,4,0x1000000000000000000000000⟩) (includeChild 96 n09116 (noneLeft _)) (by decide +kernel)
theorem n09117 : Solved ⟨6,0x60282412110f,4,0x0⟩ :=
  smaller 0x521430 0x6451032 5 (by decide +kernel)
theorem n09102 : Solved ⟨5,0x282412110f,5,0x1000101160001000000000000⟩ :=
  fork (s:=⟨5,0x282412110f,5,0x1000101160001000000000000⟩) (includeChild 48 n09103 (includeChild 65 n09111 (includeChild 66 n09112 (includeChild 68 n09113 (includeChild 72 n09114 (includeChild 80 n09115 (includeChild 96 n09117 (noneLeft _)))))))) (by decide +kernel)
theorem n09119 : Solved ⟨6,0x41302412110f,4,0x1000101140000000000000000⟩ :=
  smaller 0x435210 0x5643210 3 (by decide +kernel)
theorem n09120 : Solved ⟨6,0x42302412110f,4,0x1000101100000000000000000⟩ :=
  smaller 0x435210 0x5643210 3 (by decide +kernel)
theorem n09122 : Solved ⟨7,0x4844302412110f,3,0x1000100000000000000000000⟩ :=
  smaller 0x4365210 0x5643210 4 (by decide +kernel)
theorem n09124 : Solved ⟨8,0x605044302412110f,2,0x0⟩ :=
  fork (s:=⟨8,0x605044302412110f,2,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n09123 : Solved ⟨7,0x5044302412110f,3,0x1000000000000000000000000⟩ :=
  fork (s:=⟨7,0x5044302412110f,3,0x1000000000000000000000000⟩) (includeChild 96 n09124 (noneLeft _)) (by decide +kernel)
theorem n09125 : Solved ⟨7,0x6044302412110f,3,0x0⟩ :=
  fork (s:=⟨7,0x6044302412110f,3,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n09121 : Solved ⟨6,0x44302412110f,4,0x1000101000000000000000000⟩ :=
  fork (s:=⟨6,0x44302412110f,4,0x1000101000000000000000000⟩) (includeChild 72 n09122 (includeChild 80 n09123 (includeChild 96 n09125 (noneLeft _)))) (by decide +kernel)
theorem n09128 : Solved ⟨8,0x605048302412110f,2,0x0⟩ :=
  fork (s:=⟨8,0x605048302412110f,2,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n09127 : Solved ⟨7,0x5048302412110f,3,0x1000000000000000000000000⟩ :=
  fork (s:=⟨7,0x5048302412110f,3,0x1000000000000000000000000⟩) (includeChild 96 n09128 (noneLeft _)) (by decide +kernel)
theorem n09129 : Solved ⟨7,0x6048302412110f,3,0x0⟩ :=
  fork (s:=⟨7,0x6048302412110f,3,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n09126 : Solved ⟨6,0x48302412110f,4,0x1000100000000000000000000⟩ :=
  fork (s:=⟨6,0x48302412110f,4,0x1000100000000000000000000⟩) (includeChild 80 n09127 (includeChild 96 n09129 (noneLeft _))) (by decide +kernel)
theorem n09131 : Solved ⟨7,0x6050302412110f,3,0x0⟩ :=
  fork (s:=⟨7,0x6050302412110f,3,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n09130 : Solved ⟨6,0x50302412110f,4,0x1000000000000000000000000⟩ :=
  fork (s:=⟨6,0x50302412110f,4,0x1000000000000000000000000⟩) (includeChild 96 n09131 (noneLeft _)) (by decide +kernel)
theorem n09132 : Solved ⟨6,0x60302412110f,4,0x0⟩ :=
  fork (s:=⟨6,0x60302412110f,4,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n09118 : Solved ⟨5,0x302412110f,5,0x1000101160000000000000000⟩ :=
  fork (s:=⟨5,0x302412110f,5,0x1000101160000000000000000⟩) (includeChild 65 n09119 (includeChild 66 n09120 (includeChild 68 n09121 (includeChild 72 n09126 (includeChild 80 n09130 (includeChild 96 n09132 (noneLeft _))))))) (by decide +kernel)
theorem n09133 : Solved ⟨5,0x412412110f,5,0x1000101140000000000000000⟩ :=
  smaller 0x34210 0x5643210 3 (by decide +kernel)
theorem n09134 : Solved ⟨5,0x422412110f,5,0x1000101100000000000000000⟩ :=
  smaller 0x34210 0x5643210 3 (by decide +kernel)
theorem n09136 : Solved ⟨6,0x48442412110f,4,0x1000100000000000000000000⟩ :=
  smaller 0x354210 0x5643210 4 (by decide +kernel)
theorem n09137 : Solved ⟨6,0x50442412110f,4,0x1000000000000000000000000⟩ :=
  smaller 0x354210 0x5643210 4 (by decide +kernel)
theorem n09138 : Solved ⟨6,0x60442412110f,4,0x0⟩ :=
  fork (s:=⟨6,0x60442412110f,4,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n09135 : Solved ⟨5,0x442412110f,5,0x1000101000000000000000000⟩ :=
  fork (s:=⟨5,0x442412110f,5,0x1000101000000000000000000⟩) (includeChild 72 n09136 (includeChild 80 n09137 (includeChild 96 n09138 (noneLeft _)))) (by decide +kernel)
theorem n09140 : Solved ⟨6,0x50482412110f,4,0x1000000000000000000000000⟩ :=
  smaller 0x354210 0x5642310 4 (by decide +kernel)
theorem n09141 : Solved ⟨6,0x60482412110f,4,0x0⟩ :=
  fork (s:=⟨6,0x60482412110f,4,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n09139 : Solved ⟨5,0x482412110f,5,0x1000100000000000000000000⟩ :=
  fork (s:=⟨5,0x482412110f,5,0x1000100000000000000000000⟩) (includeChild 80 n09140 (includeChild 96 n09141 (noneLeft _))) (by decide +kernel)
theorem n09143 : Solved ⟨6,0x60502412110f,4,0x0⟩ :=
  fork (s:=⟨6,0x60502412110f,4,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n09142 : Solved ⟨5,0x502412110f,5,0x1000000000000000000000000⟩ :=
  fork (s:=⟨5,0x502412110f,5,0x1000000000000000000000000⟩) (includeChild 96 n09143 (noneLeft _)) (by decide +kernel)
theorem n09144 : Solved ⟨5,0x602412110f,5,0x0⟩ :=
  fork (s:=⟨5,0x602412110f,5,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n09101 : Solved ⟨4,0x2412110f,6,0x1000101160001010000000000⟩ :=
  fork (s:=⟨4,0x2412110f,6,0x1000101160001010000000000⟩) (includeChild 40 n09102 (includeChild 48 n09118 (includeChild 65 n09133 (includeChild 66 n09134 (includeChild 68 n09135 (includeChild 72 n09139 (includeChild 80 n09142 (includeChild 96 n09144 (noneLeft _))))))))) (by decide +kernel)
theorem n09145 : Solved ⟨4,0x2812110f,6,0x1000101160001000000000000⟩ :=
  smaller 0x3210 0x6542310 3 (by decide +kernel)
theorem n09147 : Solved ⟨5,0x413012110f,5,0x1000101140000000000000000⟩ :=
  smaller 0x34210 0x5643210 3 (by decide +kernel)
theorem n09148 : Solved ⟨5,0x423012110f,5,0x1000101100000000000000000⟩ :=
  smaller 0x34210 0x5643210 3 (by decide +kernel)
theorem n09149 : Solved ⟨5,0x443012110f,5,0x1000101000000000000000000⟩ :=
  smaller 0x34210 0x5643210 3 (by decide +kernel)
theorem n09150 : Solved ⟨5,0x483012110f,5,0x1000100000000000000000000⟩ :=
  smaller 0x34210 0x5643210 3 (by decide +kernel)
theorem n09152 : Solved ⟨6,0x60503012110f,4,0x0⟩ :=
  fork (s:=⟨6,0x60503012110f,4,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n09151 : Solved ⟨5,0x503012110f,5,0x1000000000000000000000000⟩ :=
  fork (s:=⟨5,0x503012110f,5,0x1000000000000000000000000⟩) (includeChild 96 n09152 (noneLeft _)) (by decide +kernel)
theorem n09153 : Solved ⟨5,0x603012110f,5,0x0⟩ :=
  fork (s:=⟨5,0x603012110f,5,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n09146 : Solved ⟨4,0x3012110f,6,0x1000101160000000000000000⟩ :=
  fork (s:=⟨4,0x3012110f,6,0x1000101160000000000000000⟩) (includeChild 65 n09147 (includeChild 66 n09148 (includeChild 68 n09149 (includeChild 72 n09150 (includeChild 80 n09151 (includeChild 96 n09153 (noneLeft _))))))) (by decide +kernel)
theorem n09154 : Solved ⟨4,0x4112110f,6,0x1000101140000000000000000⟩ :=
  smaller 0x3210 0x5643210 3 (by decide +kernel)
theorem n09155 : Solved ⟨4,0x4212110f,6,0x1000101100000000000000000⟩ :=
  smaller 0x3210 0x5643210 3 (by decide +kernel)
theorem n09156 : Solved ⟨4,0x4412110f,6,0x1000101000000000000000000⟩ :=
  smaller 0x3210 0x5643210 3 (by decide +kernel)
theorem n09157 : Solved ⟨4,0x4812110f,6,0x1000100000000000000000000⟩ :=
  smaller 0x3210 0x5643210 3 (by decide +kernel)
theorem n09158 : Solved ⟨4,0x5012110f,6,0x1000000000000000000000000⟩ :=
  smaller 0x3210 0x5643210 3 (by decide +kernel)
theorem n09159 : Solved ⟨4,0x6012110f,6,0x0⟩ :=
  fork (s:=⟨4,0x6012110f,6,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n09160 : Solved ⟨3,0x14110f,7,0x1000101160001011601000000⟩ :=
  smaller 0x210 0x6543120 2 (by decide +kernel)
theorem n09161 : Solved ⟨3,0x18110f,7,0x1000101160001011600000000⟩ :=
  smaller 0x210 0x6542310 2 (by decide +kernel)
theorem n09163 : Solved ⟨4,0x2221110f,6,0x1000101160001011000000000⟩ :=
  smaller 0x1320 0x6453210 2 (by decide +kernel)
theorem n09164 : Solved ⟨4,0x2421110f,6,0x1000101160001010000000000⟩ :=
  smaller 0x1320 0x6453210 2 (by decide +kernel)
theorem n09165 : Solved ⟨4,0x2821110f,6,0x1000101160001000000000000⟩ :=
  smaller 0x1320 0x6453210 2 (by decide +kernel)
theorem n09168 : Solved ⟨6,0x42413021110f,4,0x1000101100000000000000000⟩ :=
  smaller 0x325410 0x5643210 3 (by decide +kernel)
theorem n09169 : Solved ⟨6,0x44413021110f,4,0x1000101000000000000000000⟩ :=
  smaller 0x325410 0x5643210 3 (by decide +kernel)
theorem n09170 : Solved ⟨6,0x48413021110f,4,0x1000100000000000000000000⟩ :=
  smaller 0x325410 0x5643210 3 (by decide +kernel)
theorem n09172 : Solved ⟨7,0x6050413021110f,3,0x0⟩ :=
  fork (s:=⟨7,0x6050413021110f,3,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n09171 : Solved ⟨6,0x50413021110f,4,0x1000000000000000000000000⟩ :=
  fork (s:=⟨6,0x50413021110f,4,0x1000000000000000000000000⟩) (includeChild 96 n09172 (noneLeft _)) (by decide +kernel)
theorem n09173 : Solved ⟨6,0x60413021110f,4,0x0⟩ :=
  smaller 0x543120 0x6453210 5 (by decide +kernel)
theorem n09167 : Solved ⟨5,0x413021110f,5,0x1000101140000000000000000⟩ :=
  fork (s:=⟨5,0x413021110f,5,0x1000101140000000000000000⟩) (includeChild 66 n09168 (includeChild 68 n09169 (includeChild 72 n09170 (includeChild 80 n09171 (includeChild 96 n09173 (noneLeft _)))))) (by decide +kernel)
theorem n09175 : Solved ⟨6,0x44423021110f,4,0x1000101000000000000000000⟩ :=
  smaller 0x321540 0x5463201 2 (by decide +kernel)
theorem n09176 : Solved ⟨6,0x48423021110f,4,0x1000100000000000000000000⟩ :=
  smaller 0x543210 0x6542310 5 (by decide +kernel)
theorem n09178 : Solved ⟨7,0x6050423021110f,3,0x0⟩ :=
  fork (s:=⟨7,0x6050423021110f,3,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n09177 : Solved ⟨6,0x50423021110f,4,0x1000000000000000000000000⟩ :=
  fork (s:=⟨6,0x50423021110f,4,0x1000000000000000000000000⟩) (includeChild 96 n09178 (noneLeft _)) (by decide +kernel)
theorem n09179 : Solved ⟨6,0x60423021110f,4,0x0⟩ :=
  smaller 0x543120 0x6453210 5 (by decide +kernel)
theorem n09174 : Solved ⟨5,0x423021110f,5,0x1000101100000000000000000⟩ :=
  fork (s:=⟨5,0x423021110f,5,0x1000101100000000000000000⟩) (includeChild 68 n09175 (includeChild 72 n09176 (includeChild 80 n09177 (includeChild 96 n09179 (noneLeft _))))) (by decide +kernel)
theorem n09180 : Solved ⟨5,0x443021110f,5,0x1000101000000000000000000⟩ :=
  smaller 0x43210 0x6543120 4 (by decide +kernel)
theorem n09181 : Solved ⟨5,0x483021110f,5,0x1000100000000000000000000⟩ :=
  smaller 0x43210 0x6542310 4 (by decide +kernel)
theorem n09183 : Solved ⟨6,0x60503021110f,4,0x0⟩ :=
  fork (s:=⟨6,0x60503021110f,4,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n09182 : Solved ⟨5,0x503021110f,5,0x1000000000000000000000000⟩ :=
  fork (s:=⟨5,0x503021110f,5,0x1000000000000000000000000⟩) (includeChild 96 n09183 (noneLeft _)) (by decide +kernel)
theorem n09184 : Solved ⟨5,0x603021110f,5,0x0⟩ :=
  smaller 0x43120 0x6453210 4 (by decide +kernel)
theorem n09166 : Solved ⟨4,0x3021110f,6,0x1000101160000000000000000⟩ :=
  fork (s:=⟨4,0x3021110f,6,0x1000101160000000000000000⟩) (includeChild 65 n09167 (includeChild 66 n09174 (includeChild 68 n09180 (includeChild 72 n09181 (includeChild 80 n09182 (includeChild 96 n09184 (noneLeft _))))))) (by decide +kernel)
theorem n09186 : Solved ⟨5,0x424121110f,5,0x1000101100000000000000000⟩ :=
  smaller 0x24310 0x5643210 3 (by decide +kernel)
theorem n09187 : Solved ⟨5,0x444121110f,5,0x1000101000000000000000000⟩ :=
  smaller 0x24310 0x5643210 3 (by decide +kernel)
theorem n09188 : Solved ⟨5,0x484121110f,5,0x1000100000000000000000000⟩ :=
  smaller 0x24310 0x5643210 3 (by decide +kernel)
theorem n09189 : Solved ⟨5,0x504121110f,5,0x1000000000000000000000000⟩ :=
  smaller 0x24310 0x5643210 3 (by decide +kernel)
theorem n09190 : Solved ⟨5,0x604121110f,5,0x0⟩ :=
  smaller 0x43120 0x6453210 4 (by decide +kernel)
theorem n09185 : Solved ⟨4,0x4121110f,6,0x1000101140000000000000000⟩ :=
  fork (s:=⟨4,0x4121110f,6,0x1000101140000000000000000⟩) (includeChild 66 n09186 (includeChild 68 n09187 (includeChild 72 n09188 (includeChild 80 n09189 (includeChild 96 n09190 (noneLeft _)))))) (by decide +kernel)
theorem n09192 : Solved ⟨5,0x444221110f,5,0x1000101000000000000000000⟩ :=
  smaller 0x21430 0x5463201 2 (by decide +kernel)
theorem n09193 : Solved ⟨5,0x484221110f,5,0x1000100000000000000000000⟩ :=
  smaller 0x43210 0x6542310 4 (by decide +kernel)
theorem n09195 : Solved ⟨6,0x60504221110f,4,0x0⟩ :=
  fork (s:=⟨6,0x60504221110f,4,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n09194 : Solved ⟨5,0x504221110f,5,0x1000000000000000000000000⟩ :=
  fork (s:=⟨5,0x504221110f,5,0x1000000000000000000000000⟩) (includeChild 96 n09195 (noneLeft _)) (by decide +kernel)
theorem n09196 : Solved ⟨5,0x604221110f,5,0x0⟩ :=
  smaller 0x43120 0x6453210 4 (by decide +kernel)
theorem n09191 : Solved ⟨4,0x4221110f,6,0x1000101100000000000000000⟩ :=
  fork (s:=⟨4,0x4221110f,6,0x1000101100000000000000000⟩) (includeChild 68 n09192 (includeChild 72 n09193 (includeChild 80 n09194 (includeChild 96 n09196 (noneLeft _))))) (by decide +kernel)
theorem n09197 : Solved ⟨4,0x4421110f,6,0x1000101000000000000000000⟩ :=
  smaller 0x3210 0x6543120 3 (by decide +kernel)
theorem n09198 : Solved ⟨4,0x4821110f,6,0x1000100000000000000000000⟩ :=
  smaller 0x3210 0x6542310 3 (by decide +kernel)
theorem n09200 : Solved ⟨5,0x605021110f,5,0x0⟩ :=
  fork (s:=⟨5,0x605021110f,5,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n09199 : Solved ⟨4,0x5021110f,6,0x1000000000000000000000000⟩ :=
  fork (s:=⟨4,0x5021110f,6,0x1000000000000000000000000⟩) (includeChild 96 n09200 (noneLeft _)) (by decide +kernel)
theorem n09201 : Solved ⟨4,0x6021110f,6,0x0⟩ :=
  smaller 0x3120 0x6453210 3 (by decide +kernel)
theorem n09162 : Solved ⟨3,0x21110f,7,0x1000101160001011400000000⟩ :=
  fork (s:=⟨3,0x21110f,7,0x1000101160001011400000000⟩) (includeChild 34 n09163 (includeChild 36 n09164 (includeChild 40 n09165 (includeChild 48 n09166 (includeChild 65 n09185 (includeChild 66 n09191 (includeChild 68 n09197 (includeChild 72 n09198 (includeChild 80 n09199 (includeChild 96 n09201 (noneLeft _))))))))))) (by decide +kernel)
theorem n09203 : Solved ⟨4,0x2422110f,6,0x1000101160001010000000000⟩ :=
  smaller 0x1320 0x6453201 2 (by decide +kernel)
theorem n09204 : Solved ⟨4,0x2822110f,6,0x1000101160001000000000000⟩ :=
  smaller 0x3210 0x6542310 3 (by decide +kernel)
theorem n09206 : Solved ⟨5,0x413022110f,5,0x1000101140000000000000000⟩ :=
  smaller 0x32410 0x5643210 2 (by decide +kernel)
theorem n09207 : Solved ⟨5,0x423022110f,5,0x1000101100000000000000000⟩ :=
  smaller 0x43120 0x6453201 4 (by decide +kernel)
theorem n09209 : Solved ⟨6,0x48443022110f,4,0x1000100000000000000000000⟩ :=
  smaller 0x325410 0x5643120 3 (by decide +kernel)
theorem n09211 : Solved ⟨7,0x6050443022110f,3,0x0⟩ :=
  fork (s:=⟨7,0x6050443022110f,3,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n09210 : Solved ⟨6,0x50443022110f,4,0x1000000000000000000000000⟩ :=
  fork (s:=⟨6,0x50443022110f,4,0x1000000000000000000000000⟩) (includeChild 96 n09211 (noneLeft _)) (by decide +kernel)
theorem n09212 : Solved ⟨6,0x60443022110f,4,0x0⟩ :=
  smaller 0x543120 0x6453201 5 (by decide +kernel)
theorem n09208 : Solved ⟨5,0x443022110f,5,0x1000101000000000000000000⟩ :=
  fork (s:=⟨5,0x443022110f,5,0x1000101000000000000000000⟩) (includeChild 72 n09209 (includeChild 80 n09210 (includeChild 96 n09212 (noneLeft _)))) (by decide +kernel)
theorem n09213 : Solved ⟨5,0x483022110f,5,0x1000100000000000000000000⟩ :=
  smaller 0x43210 0x6542310 4 (by decide +kernel)
theorem n09215 : Solved ⟨6,0x60503022110f,4,0x0⟩ :=
  fork (s:=⟨6,0x60503022110f,4,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n09214 : Solved ⟨5,0x503022110f,5,0x1000000000000000000000000⟩ :=
  fork (s:=⟨5,0x503022110f,5,0x1000000000000000000000000⟩) (includeChild 96 n09215 (noneLeft _)) (by decide +kernel)
theorem n09216 : Solved ⟨5,0x603022110f,5,0x0⟩ :=
  smaller 0x43120 0x6453201 4 (by decide +kernel)
theorem n09205 : Solved ⟨4,0x3022110f,6,0x1000101160000000000000000⟩ :=
  fork (s:=⟨4,0x3022110f,6,0x1000101160000000000000000⟩) (includeChild 65 n09206 (includeChild 66 n09207 (includeChild 68 n09208 (includeChild 72 n09213 (includeChild 80 n09214 (includeChild 96 n09216 (noneLeft _))))))) (by decide +kernel)
theorem n09217 : Solved ⟨4,0x4122110f,6,0x1000101140000000000000000⟩ :=
  smaller 0x2310 0x5643210 2 (by decide +kernel)
theorem n09218 : Solved ⟨4,0x4222110f,6,0x1000101100000000000000000⟩ :=
  smaller 0x3120 0x6453201 3 (by decide +kernel)
theorem n09220 : Solved ⟨5,0x484422110f,5,0x1000100000000000000000000⟩ :=
  smaller 0x24310 0x5643120 3 (by decide +kernel)
theorem n09221 : Solved ⟨5,0x504422110f,5,0x1000000000000000000000000⟩ :=
  smaller 0x24310 0x5643120 3 (by decide +kernel)
theorem n09222 : Solved ⟨5,0x604422110f,5,0x0⟩ :=
  smaller 0x43120 0x6453201 4 (by decide +kernel)
theorem n09219 : Solved ⟨4,0x4422110f,6,0x1000101000000000000000000⟩ :=
  fork (s:=⟨4,0x4422110f,6,0x1000101000000000000000000⟩) (includeChild 72 n09220 (includeChild 80 n09221 (includeChild 96 n09222 (noneLeft _)))) (by decide +kernel)
theorem n09223 : Solved ⟨4,0x4822110f,6,0x1000100000000000000000000⟩ :=
  smaller 0x3210 0x6542310 3 (by decide +kernel)
theorem n09225 : Solved ⟨5,0x605022110f,5,0x0⟩ :=
  fork (s:=⟨5,0x605022110f,5,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n09224 : Solved ⟨4,0x5022110f,6,0x1000000000000000000000000⟩ :=
  fork (s:=⟨4,0x5022110f,6,0x1000000000000000000000000⟩) (includeChild 96 n09225 (noneLeft _)) (by decide +kernel)
theorem n09226 : Solved ⟨4,0x6022110f,6,0x0⟩ :=
  smaller 0x3120 0x6453201 3 (by decide +kernel)
theorem n09202 : Solved ⟨3,0x22110f,7,0x1000101160001011000000000⟩ :=
  fork (s:=⟨3,0x22110f,7,0x1000101160001011000000000⟩) (includeChild 36 n09203 (includeChild 40 n09204 (includeChild 48 n09205 (includeChild 65 n09217 (includeChild 66 n09218 (includeChild 68 n09219 (includeChild 72 n09223 (includeChild 80 n09224 (includeChild 96 n09226 (noneLeft _)))))))))) (by decide +kernel)
theorem n09227 : Solved ⟨3,0x24110f,7,0x1000101160001010000000000⟩ :=
  smaller 0x210 0x6543120 2 (by decide +kernel)
theorem n09228 : Solved ⟨3,0x28110f,7,0x1000101160001000000000000⟩ :=
  smaller 0x210 0x6542310 2 (by decide +kernel)
theorem n09230 : Solved ⟨4,0x4130110f,6,0x1000101140000000000000000⟩ :=
  smaller 0x2310 0x5643210 2 (by decide +kernel)
theorem n09231 : Solved ⟨4,0x4230110f,6,0x1000101100000000000000000⟩ :=
  smaller 0x2310 0x5643210 2 (by decide +kernel)
theorem n09232 : Solved ⟨4,0x4430110f,6,0x1000101000000000000000000⟩ :=
  smaller 0x2310 0x5643210 2 (by decide +kernel)
theorem n09233 : Solved ⟨4,0x4830110f,6,0x1000100000000000000000000⟩ :=
  smaller 0x2310 0x5643210 2 (by decide +kernel)
theorem n09235 : Solved ⟨5,0x605030110f,5,0x0⟩ :=
  fork (s:=⟨5,0x605030110f,5,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n09234 : Solved ⟨4,0x5030110f,6,0x1000000000000000000000000⟩ :=
  fork (s:=⟨4,0x5030110f,6,0x1000000000000000000000000⟩) (includeChild 96 n09235 (noneLeft _)) (by decide +kernel)
theorem n09236 : Solved ⟨4,0x6030110f,6,0x0⟩ :=
  fork (s:=⟨4,0x6030110f,6,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n09229 : Solved ⟨3,0x30110f,7,0x1000101160000000000000000⟩ :=
  fork (s:=⟨3,0x30110f,7,0x1000101160000000000000000⟩) (includeChild 65 n09230 (includeChild 66 n09231 (includeChild 68 n09232 (includeChild 72 n09233 (includeChild 80 n09234 (includeChild 96 n09236 (noneLeft _))))))) (by decide +kernel)
theorem n09237 : Solved ⟨3,0x41110f,7,0x1000101140000000000000000⟩ :=
  smaller 0x210 0x5643210 2 (by decide +kernel)
theorem n09238 : Solved ⟨3,0x42110f,7,0x1000101100000000000000000⟩ :=
  smaller 0x210 0x5643210 2 (by decide +kernel)
theorem n09239 : Solved ⟨3,0x44110f,7,0x1000101000000000000000000⟩ :=
  smaller 0x210 0x5643210 2 (by decide +kernel)
theorem n09240 : Solved ⟨3,0x48110f,7,0x1000100000000000000000000⟩ :=
  smaller 0x210 0x5643210 2 (by decide +kernel)
theorem n09241 : Solved ⟨3,0x50110f,7,0x1000000000000000000000000⟩ :=
  smaller 0x210 0x5643210 2 (by decide +kernel)
theorem n09242 : Solved ⟨3,0x60110f,7,0x0⟩ :=
  fork (s:=⟨3,0x60110f,7,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n09243 : Solved ⟨2,0x120f,8,0x1000101160001011601100000⟩ :=
  smaller 0x10 0x6543201 1 (by decide +kernel)
theorem n09244 : Solved ⟨2,0x140f,8,0x1000101160001011601000000⟩ :=
  smaller 0x10 0x6543120 1 (by decide +kernel)
theorem n09245 : Solved ⟨2,0x180f,8,0x1000101160001011600000000⟩ :=
  smaller 0x10 0x6542310 1 (by decide +kernel)
theorem n09246 : Solved ⟨2,0x210f,8,0x1000101160001011400000000⟩ :=
  smaller 0x10 0x6453210 1 (by decide +kernel)
theorem n09247 : Solved ⟨2,0x220f,8,0x1000101160001011000000000⟩ :=
  smaller 0x10 0x6453210 1 (by decide +kernel)
theorem n09248 : Solved ⟨2,0x240f,8,0x1000101160001010000000000⟩ :=
  smaller 0x10 0x6453210 1 (by decide +kernel)
theorem n09249 : Solved ⟨2,0x280f,8,0x1000101160001000000000000⟩ :=
  smaller 0x10 0x6453210 1 (by decide +kernel)
theorem n09251 : Solved ⟨3,0x41300f,7,0x1000101140000000000000000⟩ :=
  smaller 0x120 0x5643210 1 (by decide +kernel)
theorem n09252 : Solved ⟨3,0x42300f,7,0x1000101100000000000000000⟩ :=
  smaller 0x120 0x5643210 1 (by decide +kernel)
theorem n09253 : Solved ⟨3,0x44300f,7,0x1000101000000000000000000⟩ :=
  smaller 0x120 0x5643210 1 (by decide +kernel)
theorem n09254 : Solved ⟨3,0x48300f,7,0x1000100000000000000000000⟩ :=
  smaller 0x120 0x5643210 1 (by decide +kernel)
theorem n09256 : Solved ⟨4,0x6050300f,6,0x0⟩ :=
  fork (s:=⟨4,0x6050300f,6,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n09255 : Solved ⟨3,0x50300f,7,0x1000000000000000000000000⟩ :=
  fork (s:=⟨3,0x50300f,7,0x1000000000000000000000000⟩) (includeChild 96 n09256 (noneLeft _)) (by decide +kernel)
theorem n09257 : Solved ⟨3,0x60300f,7,0x0⟩ :=
  smaller 0x210 0x6453210 2 (by decide +kernel)
theorem n09250 : Solved ⟨2,0x300f,8,0x1000101160000000000000000⟩ :=
  fork (s:=⟨2,0x300f,8,0x1000101160000000000000000⟩) (includeChild 65 n09251 (includeChild 66 n09252 (includeChild 68 n09253 (includeChild 72 n09254 (includeChild 80 n09255 (includeChild 96 n09257 (noneLeft _))))))) (by decide +kernel)
end Prism.Frontier
end

section
set_option genInjectivity false
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 16384
namespace Prism.Frontier
theorem n09265 : Solved ⟨9,0x41282422181412310f,0,0x1000101140000000000000000⟩ :=
  identify 227 0xfedcba9874635210 0x6321054 (by decide +kernel)
theorem n09266 : Solved ⟨9,0x42282422181412310f,0,0x1000101100000000000000000⟩ :=
  identify 46 0xfeda9cb847362510 0x6032451 (by decide +kernel)
theorem n09267 : Solved ⟨9,0x44282422181412310f,0,0x1000101000000000000000000⟩ :=
  smaller 0x875642310 0x6543120 8 (by decide +kernel)
theorem n09268 : Solved ⟨9,0x48282422181412310f,0,0x1000100000000000000000000⟩ :=
  smaller 0x867534210 0x6542310 8 (by decide +kernel)
theorem n09269 : Solved ⟨9,0x50282422181412310f,0,0x1000000000000000000000000⟩ :=
  overfull 4 (by decide +kernel)
theorem n09270 : Solved ⟨9,0x60282422181412310f,0,0x0⟩ :=
  overfull 5 (by decide +kernel)
theorem n09264 : Solved ⟨8,0x282422181412310f,1,0x1000101160000000000000000⟩ :=
  fork (s:=⟨8,0x282422181412310f,1,0x1000101160000000000000000⟩) (includeChild 65 n09265 (includeChild 66 n09266 (includeChild 68 n09267 (includeChild 72 n09268 (includeChild 80 n09269 (includeChild 96 n09270 (noneLeft _))))))) (by decide +kernel)
theorem n09272 : Solved ⟨9,0x42412422181412310f,0,0x1000101100000000000000000⟩ :=
  identify 244 0xfecbda9784653210 0x6352041 (by decide +kernel)
theorem n09273 : Solved ⟨9,0x44412422181412310f,0,0x1000101000000000000000000⟩ :=
  smaller 0x875642310 0x6543120 8 (by decide +kernel)
theorem n09274 : Solved ⟨9,0x48412422181412310f,0,0x1000100000000000000000000⟩ :=
  identify 269 0xfedbac9876532410 0x6521304 (by decide +kernel)
theorem n09275 : Solved ⟨9,0x50412422181412310f,0,0x1000000000000000000000000⟩ :=
  overfull 4 (by decide +kernel)
theorem n09276 : Solved ⟨9,0x60412422181412310f,0,0x0⟩ :=
  identify 266 0xfedcba9784362510 0x6321045 (by decide +kernel)
theorem n09271 : Solved ⟨8,0x412422181412310f,1,0x1000101140000000000000000⟩ :=
  fork (s:=⟨8,0x412422181412310f,1,0x1000101140000000000000000⟩) (includeChild 66 n09272 (includeChild 68 n09273 (includeChild 72 n09274 (includeChild 80 n09275 (includeChild 96 n09276 (noneLeft _)))))) (by decide +kernel)
theorem n09278 : Solved ⟨9,0x44422422181412310f,0,0x1000101000000000000000000⟩ :=
  identify 172 0xfecba9d784562310 0x6305412 (by decide +kernel)
theorem n09279 : Solved ⟨9,0x48422422181412310f,0,0x1000100000000000000000000⟩ :=
  identify 257 0xfea9dbc876534210 0x6052341 (by decide +kernel)
theorem n09280 : Solved ⟨9,0x50422422181412310f,0,0x1000000000000000000000000⟩ :=
  overfull 4 (by decide +kernel)
theorem n09281 : Solved ⟨9,0x60422422181412310f,0,0x0⟩ :=
  identify 188 0xfedca9b874362510 0x6302451 (by decide +kernel)
theorem n09277 : Solved ⟨8,0x422422181412310f,1,0x1000101100000000000000000⟩ :=
  fork (s:=⟨8,0x422422181412310f,1,0x1000101100000000000000000⟩) (includeChild 68 n09278 (includeChild 72 n09279 (includeChild 80 n09280 (includeChild 96 n09281 (noneLeft _))))) (by decide +kernel)
theorem n09282 : Solved ⟨8,0x442422181412310f,1,0x1000101000000000000000000⟩ :=
  smaller 0x75642310 0x6543120 7 (by decide +kernel)
theorem n09284 : Solved ⟨9,0x50482422181412310f,0,0x1000000000000000000000000⟩ :=
  overfull 4 (by decide +kernel)
theorem n09285 : Solved ⟨9,0x60482422181412310f,0,0x0⟩ :=
  identify 268 0xfea9cbd783625410 0x6021345 (by decide +kernel)
theorem n09283 : Solved ⟨8,0x482422181412310f,1,0x1000100000000000000000000⟩ :=
  fork (s:=⟨8,0x482422181412310f,1,0x1000100000000000000000000⟩) (includeChild 80 n09284 (includeChild 96 n09285 (noneLeft _))) (by decide +kernel)
theorem n09286 : Solved ⟨8,0x502422181412310f,1,0x1000000000000000000000000⟩ :=
  overfull 4 (by decide +kernel)
theorem n09287 : Solved ⟨8,0x602422181412310f,1,0x0⟩ :=
  fork (s:=⟨8,0x602422181412310f,1,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n09263 : Solved ⟨7,0x2422181412310f,2,0x1000101160000010000000000⟩ :=
  fork (s:=⟨7,0x2422181412310f,2,0x1000101160000010000000000⟩) (includeChild 40 n09264 (includeChild 65 n09271 (includeChild 66 n09277 (includeChild 68 n09282 (includeChild 72 n09283 (includeChild 80 n09286 (includeChild 96 n09287 (noneLeft _)))))))) (by decide +kernel)
theorem n09288 : Solved ⟨7,0x2822181412310f,2,0x1000101160000000000000000⟩ :=
  smaller 0x6534210 0x6542310 6 (by decide +kernel)
theorem n09291 : Solved ⟨9,0x44424122181412310f,0,0x1000101000000000000000000⟩ :=
  identify 472 0xedcbfa9548673210 0x5362014 (by decide +kernel)
theorem n09292 : Solved ⟨9,0x48424122181412310f,0,0x1000100000000000000000000⟩ :=
  smaller 0x876534210 0x6542310 8 (by decide +kernel)
theorem n09293 : Solved ⟨9,0x50424122181412310f,0,0x1000000000000000000000000⟩ :=
  overfull 4 (by decide +kernel)
theorem n09294 : Solved ⟨9,0x60424122181412310f,0,0x0⟩ :=
  identify 1081 0xdcbafe9438675210 0x3265041 (by decide +kernel)
theorem n09290 : Solved ⟨8,0x424122181412310f,1,0x1000101100000000000000000⟩ :=
  fork (s:=⟨8,0x424122181412310f,1,0x1000101100000000000000000⟩) (includeChild 68 n09291 (includeChild 72 n09292 (includeChild 80 n09293 (includeChild 96 n09294 (noneLeft _))))) (by decide +kernel)
theorem n09296 : Solved ⟨9,0x48444122181412310f,0,0x1000100000000000000000000⟩ :=
  identify 380 0xedfcba9587643210 0x5632104 (by decide +kernel)
theorem n09297 : Solved ⟨9,0x50444122181412310f,0,0x1000000000000000000000000⟩ :=
  overfull 4 (by decide +kernel)
theorem n09298 : Solved ⟨9,0x60444122181412310f,0,0x0⟩ :=
  identify 852 0xdcfeab9487652310 0x3651204 (by decide +kernel)
theorem n09295 : Solved ⟨8,0x444122181412310f,1,0x1000101000000000000000000⟩ :=
  fork (s:=⟨8,0x444122181412310f,1,0x1000101000000000000000000⟩) (includeChild 72 n09296 (includeChild 80 n09297 (includeChild 96 n09298 (noneLeft _)))) (by decide +kernel)
theorem n09299 : Solved ⟨8,0x484122181412310f,1,0x1000100000000000000000000⟩ :=
  smaller 0x76534210 0x6542310 7 (by decide +kernel)
theorem n09300 : Solved ⟨8,0x504122181412310f,1,0x1000000000000000000000000⟩ :=
  overfull 4 (by decide +kernel)
theorem n09301 : Solved ⟨8,0x604122181412310f,1,0x0⟩ :=
  fork (s:=⟨8,0x604122181412310f,1,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n09289 : Solved ⟨7,0x4122181412310f,2,0x1000101140000000000000000⟩ :=
  fork (s:=⟨7,0x4122181412310f,2,0x1000101140000000000000000⟩) (includeChild 66 n09290 (includeChild 68 n09295 (includeChild 72 n09299 (includeChild 80 n09300 (includeChild 96 n09301 (noneLeft _)))))) (by decide +kernel)
theorem n09304 : Solved ⟨9,0x48444222181412310f,0,0x1000100000000000000000000⟩ :=
  identify 1009 0xeda9fcb587643210 0x5063214 (by decide +kernel)
theorem n09305 : Solved ⟨9,0x50444222181412310f,0,0x1000000000000000000000000⟩ :=
  overfull 4 (by decide +kernel)
theorem n09306 : Solved ⟨9,0x60444222181412310f,0,0x0⟩ :=
  identify 1087 0xdca9feb487653210 0x3065241 (by decide +kernel)
theorem n09303 : Solved ⟨8,0x444222181412310f,1,0x1000101000000000000000000⟩ :=
  fork (s:=⟨8,0x444222181412310f,1,0x1000101000000000000000000⟩) (includeChild 72 n09304 (includeChild 80 n09305 (includeChild 96 n09306 (noneLeft _)))) (by decide +kernel)
theorem n09307 : Solved ⟨8,0x484222181412310f,1,0x1000100000000000000000000⟩ :=
  smaller 0x76534210 0x6542310 7 (by decide +kernel)
theorem n09308 : Solved ⟨8,0x504222181412310f,1,0x1000000000000000000000000⟩ :=
  overfull 4 (by decide +kernel)
theorem n09309 : Solved ⟨8,0x604222181412310f,1,0x0⟩ :=
  fork (s:=⟨8,0x604222181412310f,1,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n09302 : Solved ⟨7,0x4222181412310f,2,0x1000101100000000000000000⟩ :=
  fork (s:=⟨7,0x4222181412310f,2,0x1000101100000000000000000⟩) (includeChild 68 n09303 (includeChild 72 n09307 (includeChild 80 n09308 (includeChild 96 n09309 (noneLeft _))))) (by decide +kernel)
theorem n09312 : Solved ⟨9,0x50484422181412310f,0,0x1000000000000000000000000⟩ :=
  overfull 4 (by decide +kernel)
theorem n09313 : Solved ⟨9,0x60484422181412310f,0,0x0⟩ :=
  identify 917 0xa9febcd867523410 0x651234 (by decide +kernel)
theorem n09311 : Solved ⟨8,0x484422181412310f,1,0x1000100000000000000000000⟩ :=
  fork (s:=⟨8,0x484422181412310f,1,0x1000100000000000000000000⟩) (includeChild 80 n09312 (includeChild 96 n09313 (noneLeft _))) (by decide +kernel)
theorem n09314 : Solved ⟨8,0x504422181412310f,1,0x1000000000000000000000000⟩ :=
  overfull 4 (by decide +kernel)
theorem n09315 : Solved ⟨8,0x604422181412310f,1,0x0⟩ :=
  fork (s:=⟨8,0x604422181412310f,1,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n09310 : Solved ⟨7,0x4422181412310f,2,0x1000101000000000000000000⟩ :=
  fork (s:=⟨7,0x4422181412310f,2,0x1000101000000000000000000⟩) (includeChild 72 n09311 (includeChild 80 n09314 (includeChild 96 n09315 (noneLeft _)))) (by decide +kernel)
theorem n09316 : Solved ⟨7,0x4822181412310f,2,0x1000100000000000000000000⟩ :=
  smaller 0x6534210 0x6542310 6 (by decide +kernel)
theorem n09317 : Solved ⟨7,0x5022181412310f,2,0x1000000000000000000000000⟩ :=
  overfull 4 (by decide +kernel)
theorem n09318 : Solved ⟨7,0x6022181412310f,2,0x0⟩ :=
  fork (s:=⟨7,0x6022181412310f,2,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n09262 : Solved ⟨6,0x22181412310f,3,0x1000101160000011000000000⟩ :=
  fork (s:=⟨6,0x22181412310f,3,0x1000101160000011000000000⟩) (includeChild 36 n09263 (includeChild 40 n09288 (includeChild 65 n09289 (includeChild 66 n09302 (includeChild 68 n09310 (includeChild 72 n09316 (includeChild 80 n09317 (includeChild 96 n09318 (noneLeft _))))))))) (by decide +kernel)
theorem n09319 : Solved ⟨6,0x24181412310f,3,0x1000101160000010000000000⟩ :=
  smaller 0x542310 0x6543120 5 (by decide +kernel)
theorem n09320 : Solved ⟨6,0x28181412310f,3,0x1000101160000000000000000⟩ :=
  smaller 0x534210 0x6542310 5 (by decide +kernel)
theorem n09324 : Solved ⟨9,0x48444241181412310f,0,0x1000100000000000000000000⟩ :=
  identify 426 0xfedcba9847362510 0x5321064 (by decide +kernel)
theorem n09325 : Solved ⟨9,0x50444241181412310f,0,0x1000000000000000000000000⟩ :=
  overfull 4 (by decide +kernel)
theorem n09326 : Solved ⟨9,0x60444241181412310f,0,0x0⟩ :=
  identify 503 0xfedcba9847362510 0x5321064 (by decide +kernel)
theorem n09323 : Solved ⟨8,0x444241181412310f,1,0x1000101000000000000000000⟩ :=
  fork (s:=⟨8,0x444241181412310f,1,0x1000101000000000000000000⟩) (includeChild 72 n09324 (includeChild 80 n09325 (includeChild 96 n09326 (noneLeft _)))) (by decide +kernel)
theorem n09327 : Solved ⟨8,0x484241181412310f,1,0x1000100000000000000000000⟩ :=
  smaller 0x76534210 0x6542310 7 (by decide +kernel)
theorem n09328 : Solved ⟨8,0x504241181412310f,1,0x1000000000000000000000000⟩ :=
  overfull 4 (by decide +kernel)
theorem n09329 : Solved ⟨8,0x604241181412310f,1,0x0⟩ :=
  fork (s:=⟨8,0x604241181412310f,1,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n09322 : Solved ⟨7,0x4241181412310f,2,0x1000101100000000000000000⟩ :=
  fork (s:=⟨7,0x4241181412310f,2,0x1000101100000000000000000⟩) (includeChild 68 n09323 (includeChild 72 n09327 (includeChild 80 n09328 (includeChild 96 n09329 (noneLeft _))))) (by decide +kernel)
theorem n09330 : Solved ⟨7,0x4441181412310f,2,0x1000101000000000000000000⟩ :=
  smaller 0x6542310 0x6543120 6 (by decide +kernel)
theorem n09331 : Solved ⟨7,0x4841181412310f,2,0x1000100000000000000000000⟩ :=
  smaller 0x6534210 0x6542310 6 (by decide +kernel)
theorem n09332 : Solved ⟨7,0x5041181412310f,2,0x1000000000000000000000000⟩ :=
  overfull 4 (by decide +kernel)
theorem n09333 : Solved ⟨7,0x6041181412310f,2,0x0⟩ :=
  fork (s:=⟨7,0x6041181412310f,2,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n09321 : Solved ⟨6,0x41181412310f,3,0x1000101140000000000000000⟩ :=
  fork (s:=⟨6,0x41181412310f,3,0x1000101140000000000000000⟩) (includeChild 66 n09322 (includeChild 68 n09330 (includeChild 72 n09331 (includeChild 80 n09332 (includeChild 96 n09333 (noneLeft _)))))) (by decide +kernel)
theorem n09337 : Solved ⟨9,0x50484442181412310f,0,0x1000000000000000000000000⟩ :=
  overfull 4 (by decide +kernel)
theorem n09338 : Solved ⟨9,0x60484442181412310f,0,0x0⟩ :=
  identify 1013 0xfea9dcb874635210 0x5032164 (by decide +kernel)
theorem n09336 : Solved ⟨8,0x484442181412310f,1,0x1000100000000000000000000⟩ :=
  fork (s:=⟨8,0x484442181412310f,1,0x1000100000000000000000000⟩) (includeChild 80 n09337 (includeChild 96 n09338 (noneLeft _))) (by decide +kernel)
theorem n09339 : Solved ⟨8,0x504442181412310f,1,0x1000000000000000000000000⟩ :=
  overfull 4 (by decide +kernel)
theorem n09340 : Solved ⟨8,0x604442181412310f,1,0x0⟩ :=
  fork (s:=⟨8,0x604442181412310f,1,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n09335 : Solved ⟨7,0x4442181412310f,2,0x1000101000000000000000000⟩ :=
  fork (s:=⟨7,0x4442181412310f,2,0x1000101000000000000000000⟩) (includeChild 72 n09336 (includeChild 80 n09339 (includeChild 96 n09340 (noneLeft _)))) (by decide +kernel)
theorem n09341 : Solved ⟨7,0x4842181412310f,2,0x1000100000000000000000000⟩ :=
  smaller 0x6534210 0x6542310 6 (by decide +kernel)
theorem n09342 : Solved ⟨7,0x5042181412310f,2,0x1000000000000000000000000⟩ :=
  overfull 4 (by decide +kernel)
theorem n09343 : Solved ⟨7,0x6042181412310f,2,0x0⟩ :=
  fork (s:=⟨7,0x6042181412310f,2,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n09334 : Solved ⟨6,0x42181412310f,3,0x1000101100000000000000000⟩ :=
  fork (s:=⟨6,0x42181412310f,3,0x1000101100000000000000000⟩) (includeChild 68 n09335 (includeChild 72 n09341 (includeChild 80 n09342 (includeChild 96 n09343 (noneLeft _))))) (by decide +kernel)
theorem n09344 : Solved ⟨6,0x44181412310f,3,0x1000101000000000000000000⟩ :=
  smaller 0x542310 0x6543120 5 (by decide +kernel)
theorem n09345 : Solved ⟨6,0x48181412310f,3,0x1000100000000000000000000⟩ :=
  smaller 0x534210 0x6542310 5 (by decide +kernel)
theorem n09346 : Solved ⟨6,0x50181412310f,3,0x1000000000000000000000000⟩ :=
  overfull 4 (by decide +kernel)
theorem n09347 : Solved ⟨6,0x60181412310f,3,0x0⟩ :=
  fork (s:=⟨6,0x60181412310f,3,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n09261 : Solved ⟨5,0x181412310f,4,0x1000101160000011400000000⟩ :=
  fork (s:=⟨5,0x181412310f,4,0x1000101160000011400000000⟩) (includeChild 34 n09262 (includeChild 36 n09319 (includeChild 40 n09320 (includeChild 65 n09321 (includeChild 66 n09334 (includeChild 68 n09344 (includeChild 72 n09345 (includeChild 80 n09346 (includeChild 96 n09347 (noneLeft _)))))))))) (by decide +kernel)
theorem n09350 : Solved ⟨7,0x2824221412310f,2,0x1000101160000000000000000⟩ :=
  smaller 0x3265410 0x6453210 4 (by decide +kernel)
theorem n09353 : Solved ⟨9,0x44424124221412310f,0,0x1000101000000000000000000⟩ :=
  identify 532 0xcbafde9678234510 0x3645012 (by decide +kernel)
theorem n09354 : Solved ⟨9,0x48424124221412310f,0,0x1000100000000000000000000⟩ :=
  identify 686 0xcbedfa9854326710 0x3546201 (by decide +kernel)
theorem n09355 : Solved ⟨9,0x50424124221412310f,0,0x1000000000000000000000000⟩ :=
  identify 845 0xdcbfea9687543210 0x3652041 (by decide +kernel)
theorem n09356 : Solved ⟨9,0x60424124221412310f,0,0x0⟩ :=
  smaller 0x876325410 0x6453210 8 (by decide +kernel)
theorem n09352 : Solved ⟨8,0x424124221412310f,1,0x1000101100000000000000000⟩ :=
  fork (s:=⟨8,0x424124221412310f,1,0x1000101100000000000000000⟩) (includeChild 68 n09353 (includeChild 72 n09354 (includeChild 80 n09355 (includeChild 96 n09356 (noneLeft _))))) (by decide +kernel)
theorem n09357 : Solved ⟨8,0x444124221412310f,1,0x1000101000000000000000000⟩ :=
  smaller 0x76452310 0x6543120 7 (by decide +kernel)
theorem n09359 : Solved ⟨9,0x50484124221412310f,0,0x1000000000000000000000000⟩ :=
  identify 885 0xdcefba9754683210 0x3562104 (by decide +kernel)
theorem n09360 : Solved ⟨9,0x60484124221412310f,0,0x0⟩ :=
  smaller 0x876325410 0x6453210 8 (by decide +kernel)
theorem n09358 : Solved ⟨8,0x484124221412310f,1,0x1000100000000000000000000⟩ :=
  fork (s:=⟨8,0x484124221412310f,1,0x1000100000000000000000000⟩) (includeChild 80 n09359 (includeChild 96 n09360 (noneLeft _))) (by decide +kernel)
theorem n09362 : Solved ⟨9,0x60504124221412310f,0,0x0⟩ :=
  identify 939 0xedcfba9687534210 0x3621054 (by decide +kernel)
theorem n09361 : Solved ⟨8,0x504124221412310f,1,0x1000000000000000000000000⟩ :=
  fork (s:=⟨8,0x504124221412310f,1,0x1000000000000000000000000⟩) (includeChild 96 n09362 (noneLeft _)) (by decide +kernel)
theorem n09363 : Solved ⟨8,0x604124221412310f,1,0x0⟩ :=
  smaller 0x76325410 0x6453210 7 (by decide +kernel)
theorem n09351 : Solved ⟨7,0x4124221412310f,2,0x1000101140000000000000000⟩ :=
  fork (s:=⟨7,0x4124221412310f,2,0x1000101140000000000000000⟩) (includeChild 66 n09352 (includeChild 68 n09357 (includeChild 72 n09358 (includeChild 80 n09361 (includeChild 96 n09363 (noneLeft _)))))) (by decide +kernel)
theorem n09366 : Solved ⟨9,0x48444224221412310f,0,0x1000100000000000000000000⟩ :=
  identify 1055 0xcba9def823456710 0x3045612 (by decide +kernel)
theorem n09367 : Solved ⟨9,0x50444224221412310f,0,0x1000000000000000000000000⟩ :=
  identify 1051 0xdcba9fe867452310 0x3065412 (by decide +kernel)
theorem n09368 : Solved ⟨9,0x60444224221412310f,0,0x0⟩ :=
  smaller 0x876325410 0x6453210 8 (by decide +kernel)
theorem n09365 : Solved ⟨8,0x444224221412310f,1,0x1000101000000000000000000⟩ :=
  fork (s:=⟨8,0x444224221412310f,1,0x1000101000000000000000000⟩) (includeChild 72 n09366 (includeChild 80 n09367 (includeChild 96 n09368 (noneLeft _)))) (by decide +kernel)
theorem n09370 : Solved ⟨9,0x50484224221412310f,0,0x1000000000000000000000000⟩ :=
  identify 1090 0xdca9efb754863210 0x3056241 (by decide +kernel)
theorem n09371 : Solved ⟨9,0x60484224221412310f,0,0x0⟩ :=
  smaller 0x876325410 0x6453210 8 (by decide +kernel)
theorem n09369 : Solved ⟨8,0x484224221412310f,1,0x1000100000000000000000000⟩ :=
  fork (s:=⟨8,0x484224221412310f,1,0x1000100000000000000000000⟩) (includeChild 80 n09370 (includeChild 96 n09371 (noneLeft _))) (by decide +kernel)
theorem n09373 : Solved ⟨9,0x60504224221412310f,0,0x0⟩ :=
  identify 1107 0xedca9fb876534210 0x3062541 (by decide +kernel)
theorem n09372 : Solved ⟨8,0x504224221412310f,1,0x1000000000000000000000000⟩ :=
  fork (s:=⟨8,0x504224221412310f,1,0x1000000000000000000000000⟩) (includeChild 96 n09373 (noneLeft _)) (by decide +kernel)
theorem n09374 : Solved ⟨8,0x604224221412310f,1,0x0⟩ :=
  smaller 0x76325410 0x6453210 7 (by decide +kernel)
theorem n09364 : Solved ⟨7,0x4224221412310f,2,0x1000101100000000000000000⟩ :=
  fork (s:=⟨7,0x4224221412310f,2,0x1000101100000000000000000⟩) (includeChild 68 n09365 (includeChild 72 n09369 (includeChild 80 n09372 (includeChild 96 n09374 (noneLeft _))))) (by decide +kernel)
theorem n09375 : Solved ⟨7,0x4424221412310f,2,0x1000101000000000000000000⟩ :=
  smaller 0x6452310 0x6543120 6 (by decide +kernel)
theorem n09378 : Solved ⟨9,0x60504824221412310f,0,0x0⟩ :=
  identify 1120 0xa9edfcb678352410 0x362145 (by decide +kernel)
theorem n09377 : Solved ⟨8,0x504824221412310f,1,0x1000000000000000000000000⟩ :=
  fork (s:=⟨8,0x504824221412310f,1,0x1000000000000000000000000⟩) (includeChild 96 n09378 (noneLeft _)) (by decide +kernel)
theorem n09379 : Solved ⟨8,0x604824221412310f,1,0x0⟩ :=
  smaller 0x76325410 0x6453210 7 (by decide +kernel)
theorem n09376 : Solved ⟨7,0x4824221412310f,2,0x1000100000000000000000000⟩ :=
  fork (s:=⟨7,0x4824221412310f,2,0x1000100000000000000000000⟩) (includeChild 80 n09377 (includeChild 96 n09379 (noneLeft _))) (by decide +kernel)
theorem n09381 : Solved ⟨8,0x605024221412310f,1,0x0⟩ :=
  fork (s:=⟨8,0x605024221412310f,1,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n09380 : Solved ⟨7,0x5024221412310f,2,0x1000000000000000000000000⟩ :=
  fork (s:=⟨7,0x5024221412310f,2,0x1000000000000000000000000⟩) (includeChild 96 n09381 (noneLeft _)) (by decide +kernel)
theorem n09382 : Solved ⟨7,0x6024221412310f,2,0x0⟩ :=
  smaller 0x6325410 0x6453210 6 (by decide +kernel)
theorem n09349 : Solved ⟨6,0x24221412310f,3,0x1000101160000010000000000⟩ :=
  fork (s:=⟨6,0x24221412310f,3,0x1000101160000010000000000⟩) (includeChild 40 n09350 (includeChild 65 n09351 (includeChild 66 n09364 (includeChild 68 n09375 (includeChild 72 n09376 (includeChild 80 n09380 (includeChild 96 n09382 (noneLeft _)))))))) (by decide +kernel)
theorem n09386 : Solved ⟨9,0x44424128221412310f,0,0x1000101000000000000000000⟩ :=
  identify 683 0xcbfdea9586732410 0x3645201 (by decide +kernel)
theorem n09387 : Solved ⟨9,0x48424128221412310f,0,0x1000100000000000000000000⟩ :=
  smaller 0x876325410 0x6452310 8 (by decide +kernel)
theorem n09388 : Solved ⟨9,0x50424128221412310f,0,0x1000000000000000000000000⟩ :=
  identify 1083 0xbadcfe9356874210 0x2365041 (by decide +kernel)
theorem n09389 : Solved ⟨9,0x60424128221412310f,0,0x0⟩ :=
  smaller 0x876325410 0x6452310 8 (by decide +kernel)
theorem n09385 : Solved ⟨8,0x424128221412310f,1,0x1000101100000000000000000⟩ :=
  fork (s:=⟨8,0x424128221412310f,1,0x1000101100000000000000000⟩) (includeChild 68 n09386 (includeChild 72 n09387 (includeChild 80 n09388 (includeChild 96 n09389 (noneLeft _))))) (by decide +kernel)
theorem n09391 : Solved ⟨9,0x48444128221412310f,0,0x1000100000000000000000000⟩ :=
  identify 321 0xfaedbc9786425310 0x6154230 (by decide +kernel)
theorem n09392 : Solved ⟨9,0x50444128221412310f,0,0x1000000000000000000000000⟩ :=
  identify 884 0xdcfeab9576842310 0x3651204 (by decide +kernel)
theorem n09393 : Solved ⟨9,0x60444128221412310f,0,0x0⟩ :=
  identify 851 0xdcfeab9576823410 0x3641205 (by decide +kernel)
theorem n09390 : Solved ⟨8,0x444128221412310f,1,0x1000101000000000000000000⟩ :=
  fork (s:=⟨8,0x444128221412310f,1,0x1000101000000000000000000⟩) (includeChild 72 n09391 (includeChild 80 n09392 (includeChild 96 n09393 (noneLeft _)))) (by decide +kernel)
theorem n09394 : Solved ⟨8,0x484128221412310f,1,0x1000100000000000000000000⟩ :=
  smaller 0x76325410 0x6452310 7 (by decide +kernel)
theorem n09396 : Solved ⟨9,0x60504128221412310f,0,0x0⟩ :=
  identify 1114 0xedcbfa9536782410 0x3261045 (by decide +kernel)
theorem n09395 : Solved ⟨8,0x504128221412310f,1,0x1000000000000000000000000⟩ :=
  fork (s:=⟨8,0x504128221412310f,1,0x1000000000000000000000000⟩) (includeChild 96 n09396 (noneLeft _)) (by decide +kernel)
theorem n09397 : Solved ⟨8,0x604128221412310f,1,0x0⟩ :=
  smaller 0x76325410 0x6452310 7 (by decide +kernel)
theorem n09384 : Solved ⟨7,0x4128221412310f,2,0x1000101140000000000000000⟩ :=
  fork (s:=⟨7,0x4128221412310f,2,0x1000101140000000000000000⟩) (includeChild 66 n09385 (includeChild 68 n09390 (includeChild 72 n09394 (includeChild 80 n09395 (includeChild 96 n09397 (noneLeft _)))))) (by decide +kernel)
theorem n09400 : Solved ⟨9,0x48444228221412310f,0,0x1000100000000000000000000⟩ :=
  identify 925 0xa9fdcbe876325410 0x643251 (by decide +kernel)
theorem n09401 : Solved ⟨9,0x50444228221412310f,0,0x1000000000000000000000000⟩ :=
  identify 1089 0xdca9feb578643210 0x3065241 (by decide +kernel)
theorem n09402 : Solved ⟨9,0x60444228221412310f,0,0x0⟩ :=
  identify 1086 0xdca9feb578632410 0x3064251 (by decide +kernel)
theorem n09399 : Solved ⟨8,0x444228221412310f,1,0x1000101000000000000000000⟩ :=
  fork (s:=⟨8,0x444228221412310f,1,0x1000101000000000000000000⟩) (includeChild 72 n09400 (includeChild 80 n09401 (includeChild 96 n09402 (noneLeft _)))) (by decide +kernel)
theorem n09403 : Solved ⟨8,0x484228221412310f,1,0x1000100000000000000000000⟩ :=
  smaller 0x76325410 0x6452310 7 (by decide +kernel)
theorem n09405 : Solved ⟨9,0x60504228221412310f,0,0x0⟩ :=
  identify 1125 0xedcba9f537862410 0x3206451 (by decide +kernel)
theorem n09404 : Solved ⟨8,0x504228221412310f,1,0x1000000000000000000000000⟩ :=
  fork (s:=⟨8,0x504228221412310f,1,0x1000000000000000000000000⟩) (includeChild 96 n09405 (noneLeft _)) (by decide +kernel)
theorem n09406 : Solved ⟨8,0x604228221412310f,1,0x0⟩ :=
  smaller 0x76325410 0x6452310 7 (by decide +kernel)
theorem n09398 : Solved ⟨7,0x4228221412310f,2,0x1000101100000000000000000⟩ :=
  fork (s:=⟨7,0x4228221412310f,2,0x1000101100000000000000000⟩) (includeChild 68 n09399 (includeChild 72 n09403 (includeChild 80 n09404 (includeChild 96 n09406 (noneLeft _))))) (by decide +kernel)
theorem n09409 : Solved ⟨9,0x50484428221412310f,0,0x1000000000000000000000000⟩ :=
  identify 915 0xa9febcd678452310 0x651234 (by decide +kernel)
theorem n09410 : Solved ⟨9,0x60484428221412310f,0,0x0⟩ :=
  smaller 0x867325410 0x6452310 8 (by decide +kernel)
theorem n09408 : Solved ⟨8,0x484428221412310f,1,0x1000100000000000000000000⟩ :=
  fork (s:=⟨8,0x484428221412310f,1,0x1000100000000000000000000⟩) (includeChild 80 n09409 (includeChild 96 n09410 (noneLeft _))) (by decide +kernel)
theorem n09412 : Solved ⟨9,0x60504428221412310f,0,0x0⟩ :=
  identify 1116 0xeda9fbc567824310 0x3061245 (by decide +kernel)
theorem n09411 : Solved ⟨8,0x504428221412310f,1,0x1000000000000000000000000⟩ :=
  fork (s:=⟨8,0x504428221412310f,1,0x1000000000000000000000000⟩) (includeChild 96 n09412 (noneLeft _)) (by decide +kernel)
theorem n09413 : Solved ⟨8,0x604428221412310f,1,0x0⟩ :=
  fork (s:=⟨8,0x604428221412310f,1,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n09407 : Solved ⟨7,0x4428221412310f,2,0x1000101000000000000000000⟩ :=
  fork (s:=⟨7,0x4428221412310f,2,0x1000101000000000000000000⟩) (includeChild 72 n09408 (includeChild 80 n09411 (includeChild 96 n09413 (noneLeft _)))) (by decide +kernel)
theorem n09414 : Solved ⟨7,0x4828221412310f,2,0x1000100000000000000000000⟩ :=
  smaller 0x6325410 0x6452310 6 (by decide +kernel)
theorem n09416 : Solved ⟨8,0x605028221412310f,1,0x0⟩ :=
  fork (s:=⟨8,0x605028221412310f,1,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n09415 : Solved ⟨7,0x5028221412310f,2,0x1000000000000000000000000⟩ :=
  fork (s:=⟨7,0x5028221412310f,2,0x1000000000000000000000000⟩) (includeChild 96 n09416 (noneLeft _)) (by decide +kernel)
theorem n09417 : Solved ⟨7,0x6028221412310f,2,0x0⟩ :=
  smaller 0x6325410 0x6452310 6 (by decide +kernel)
theorem n09383 : Solved ⟨6,0x28221412310f,3,0x1000101160000000000000000⟩ :=
  fork (s:=⟨6,0x28221412310f,3,0x1000101160000000000000000⟩) (includeChild 65 n09384 (includeChild 66 n09398 (includeChild 68 n09407 (includeChild 72 n09414 (includeChild 80 n09415 (includeChild 96 n09417 (noneLeft _))))))) (by decide +kernel)
theorem n09421 : Solved ⟨9,0x48444241221412310f,0,0x1000100000000000000000000⟩ :=
  identify 839 0xfecbad9483725610 0x5324061 (by decide +kernel)
theorem n09422 : Solved ⟨9,0x50444241221412310f,0,0x1000000000000000000000000⟩ :=
  identify 938 0xdcbfea9473586210 0x3520641 (by decide +kernel)
theorem n09423 : Solved ⟨9,0x60444241221412310f,0,0x0⟩ :=
  identify 847 0xdcbfea9843275610 0x3542061 (by decide +kernel)
theorem n09420 : Solved ⟨8,0x444241221412310f,1,0x1000101000000000000000000⟩ :=
  fork (s:=⟨8,0x444241221412310f,1,0x1000101000000000000000000⟩) (includeChild 72 n09421 (includeChild 80 n09422 (includeChild 96 n09423 (noneLeft _)))) (by decide +kernel)
theorem n09425 : Solved ⟨9,0x50484241221412310f,0,0x1000000000000000000000000⟩ :=
  identify 751 0xfebadc9437568210 0x5230614 (by decide +kernel)
theorem n09426 : Solved ⟨9,0x60484241221412310f,0,0x0⟩ :=
  identify 1085 0xdcbafe9738425610 0x3254061 (by decide +kernel)
theorem n09424 : Solved ⟨8,0x484241221412310f,1,0x1000100000000000000000000⟩ :=
  fork (s:=⟨8,0x484241221412310f,1,0x1000100000000000000000000⟩) (includeChild 80 n09425 (includeChild 96 n09426 (noneLeft _))) (by decide +kernel)
theorem n09428 : Solved ⟨9,0x60504241221412310f,0,0x0⟩ :=
  identify 1106 0xedcbaf9384576210 0x3250641 (by decide +kernel)
theorem n09427 : Solved ⟨8,0x504241221412310f,1,0x1000000000000000000000000⟩ :=
  fork (s:=⟨8,0x504241221412310f,1,0x1000000000000000000000000⟩) (includeChild 96 n09428 (noneLeft _)) (by decide +kernel)
theorem n09429 : Solved ⟨8,0x604241221412310f,1,0x0⟩ :=
  fork (s:=⟨8,0x604241221412310f,1,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n09419 : Solved ⟨7,0x4241221412310f,2,0x1000101100000000000000000⟩ :=
  fork (s:=⟨7,0x4241221412310f,2,0x1000101100000000000000000⟩) (includeChild 68 n09420 (includeChild 72 n09424 (includeChild 80 n09427 (includeChild 96 n09429 (noneLeft _))))) (by decide +kernel)
theorem n09432 : Solved ⟨9,0x50484441221412310f,0,0x1000000000000000000000000⟩ :=
  identify 661 0xfedcba9476325810 0x5321064 (by decide +kernel)
theorem n09433 : Solved ⟨9,0x60484441221412310f,0,0x0⟩ :=
  identify 854 0xdcfeba9748326510 0x3542106 (by decide +kernel)
theorem n09431 : Solved ⟨8,0x484441221412310f,1,0x1000100000000000000000000⟩ :=
  fork (s:=⟨8,0x484441221412310f,1,0x1000100000000000000000000⟩) (includeChild 80 n09432 (includeChild 96 n09433 (noneLeft _))) (by decide +kernel)
theorem n09435 : Solved ⟨9,0x60504441221412310f,0,0x0⟩ :=
  identify 940 0xedcfba9486325710 0x3521064 (by decide +kernel)
theorem n09434 : Solved ⟨8,0x504441221412310f,1,0x1000000000000000000000000⟩ :=
  fork (s:=⟨8,0x504441221412310f,1,0x1000000000000000000000000⟩) (includeChild 96 n09435 (noneLeft _)) (by decide +kernel)
theorem n09436 : Solved ⟨8,0x604441221412310f,1,0x0⟩ :=
  fork (s:=⟨8,0x604441221412310f,1,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n09430 : Solved ⟨7,0x4441221412310f,2,0x1000101000000000000000000⟩ :=
  fork (s:=⟨7,0x4441221412310f,2,0x1000101000000000000000000⟩) (includeChild 72 n09431 (includeChild 80 n09434 (includeChild 96 n09436 (noneLeft _)))) (by decide +kernel)
theorem n09439 : Solved ⟨9,0x60504841221412310f,0,0x0⟩ :=
  identify 1115 0xcbedfa9364825710 0x2351064 (by decide +kernel)
theorem n09438 : Solved ⟨8,0x504841221412310f,1,0x1000000000000000000000000⟩ :=
  fork (s:=⟨8,0x504841221412310f,1,0x1000000000000000000000000⟩) (includeChild 96 n09439 (noneLeft _)) (by decide +kernel)
theorem n09440 : Solved ⟨8,0x604841221412310f,1,0x0⟩ :=
  fork (s:=⟨8,0x604841221412310f,1,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n09437 : Solved ⟨7,0x4841221412310f,2,0x1000100000000000000000000⟩ :=
  fork (s:=⟨7,0x4841221412310f,2,0x1000100000000000000000000⟩) (includeChild 80 n09438 (includeChild 96 n09440 (noneLeft _))) (by decide +kernel)
theorem n09442 : Solved ⟨8,0x605041221412310f,1,0x0⟩ :=
  fork (s:=⟨8,0x605041221412310f,1,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n09441 : Solved ⟨7,0x5041221412310f,2,0x1000000000000000000000000⟩ :=
  fork (s:=⟨7,0x5041221412310f,2,0x1000000000000000000000000⟩) (includeChild 96 n09442 (noneLeft _)) (by decide +kernel)
theorem n09443 : Solved ⟨7,0x6041221412310f,2,0x0⟩ :=
  fork (s:=⟨7,0x6041221412310f,2,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n09418 : Solved ⟨6,0x41221412310f,3,0x1000101140000000000000000⟩ :=
  fork (s:=⟨6,0x41221412310f,3,0x1000101140000000000000000⟩) (includeChild 66 n09419 (includeChild 68 n09430 (includeChild 72 n09437 (includeChild 80 n09441 (includeChild 96 n09443 (noneLeft _)))))) (by decide +kernel)
theorem n09447 : Solved ⟨9,0x50484442221412310f,0,0x1000000000000000000000000⟩ :=
  identify 901 0xfedca9b476358210 0x5302614 (by decide +kernel)
theorem n09448 : Solved ⟨9,0x60484442221412310f,0,0x0⟩ :=
  identify 1088 0xdca9feb784326510 0x3054261 (by decide +kernel)
theorem n09446 : Solved ⟨8,0x484442221412310f,1,0x1000100000000000000000000⟩ :=
  fork (s:=⟨8,0x484442221412310f,1,0x1000100000000000000000000⟩) (includeChild 80 n09447 (includeChild 96 n09448 (noneLeft _))) (by decide +kernel)
theorem n09450 : Solved ⟨9,0x60504442221412310f,0,0x0⟩ :=
  identify 1108 0xedca9fb846375210 0x3052641 (by decide +kernel)
theorem n09449 : Solved ⟨8,0x504442221412310f,1,0x1000000000000000000000000⟩ :=
  fork (s:=⟨8,0x504442221412310f,1,0x1000000000000000000000000⟩) (includeChild 96 n09450 (noneLeft _)) (by decide +kernel)
theorem n09451 : Solved ⟨8,0x604442221412310f,1,0x0⟩ :=
  fork (s:=⟨8,0x604442221412310f,1,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n09445 : Solved ⟨7,0x4442221412310f,2,0x1000101000000000000000000⟩ :=
  fork (s:=⟨7,0x4442221412310f,2,0x1000101000000000000000000⟩) (includeChild 72 n09446 (includeChild 80 n09449 (includeChild 96 n09451 (noneLeft _)))) (by decide +kernel)
theorem n09454 : Solved ⟨9,0x60504842221412310f,0,0x0⟩ :=
  identify 1127 0xcbeda9f368475210 0x2305641 (by decide +kernel)
theorem n09453 : Solved ⟨8,0x504842221412310f,1,0x1000000000000000000000000⟩ :=
  fork (s:=⟨8,0x504842221412310f,1,0x1000000000000000000000000⟩) (includeChild 96 n09454 (noneLeft _)) (by decide +kernel)
theorem n09455 : Solved ⟨8,0x604842221412310f,1,0x0⟩ :=
  fork (s:=⟨8,0x604842221412310f,1,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n09452 : Solved ⟨7,0x4842221412310f,2,0x1000100000000000000000000⟩ :=
  fork (s:=⟨7,0x4842221412310f,2,0x1000100000000000000000000⟩) (includeChild 80 n09453 (includeChild 96 n09455 (noneLeft _))) (by decide +kernel)
theorem n09457 : Solved ⟨8,0x605042221412310f,1,0x0⟩ :=
  fork (s:=⟨8,0x605042221412310f,1,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n09456 : Solved ⟨7,0x5042221412310f,2,0x1000000000000000000000000⟩ :=
  fork (s:=⟨7,0x5042221412310f,2,0x1000000000000000000000000⟩) (includeChild 96 n09457 (noneLeft _)) (by decide +kernel)
theorem n09458 : Solved ⟨7,0x6042221412310f,2,0x0⟩ :=
  fork (s:=⟨7,0x6042221412310f,2,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n09444 : Solved ⟨6,0x42221412310f,3,0x1000101100000000000000000⟩ :=
  fork (s:=⟨6,0x42221412310f,3,0x1000101100000000000000000⟩) (includeChild 68 n09445 (includeChild 72 n09452 (includeChild 80 n09456 (includeChild 96 n09458 (noneLeft _))))) (by decide +kernel)
theorem n09462 : Solved ⟨9,0x60504844221412310f,0,0x0⟩ :=
  identify 1119 0xeda9fcb648352710 0x3052146 (by decide +kernel)
theorem n09461 : Solved ⟨8,0x504844221412310f,1,0x1000000000000000000000000⟩ :=
  fork (s:=⟨8,0x504844221412310f,1,0x1000000000000000000000000⟩) (includeChild 96 n09462 (noneLeft _)) (by decide +kernel)
theorem n09463 : Solved ⟨8,0x604844221412310f,1,0x0⟩ :=
  fork (s:=⟨8,0x604844221412310f,1,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n09460 : Solved ⟨7,0x4844221412310f,2,0x1000100000000000000000000⟩ :=
  fork (s:=⟨7,0x4844221412310f,2,0x1000100000000000000000000⟩) (includeChild 80 n09461 (includeChild 96 n09463 (noneLeft _))) (by decide +kernel)
theorem n09465 : Solved ⟨8,0x605044221412310f,1,0x0⟩ :=
  fork (s:=⟨8,0x605044221412310f,1,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n09464 : Solved ⟨7,0x5044221412310f,2,0x1000000000000000000000000⟩ :=
  fork (s:=⟨7,0x5044221412310f,2,0x1000000000000000000000000⟩) (includeChild 96 n09465 (noneLeft _)) (by decide +kernel)
theorem n09466 : Solved ⟨7,0x6044221412310f,2,0x0⟩ :=
  fork (s:=⟨7,0x6044221412310f,2,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n09459 : Solved ⟨6,0x44221412310f,3,0x1000101000000000000000000⟩ :=
  fork (s:=⟨6,0x44221412310f,3,0x1000101000000000000000000⟩) (includeChild 72 n09460 (includeChild 80 n09464 (includeChild 96 n09466 (noneLeft _)))) (by decide +kernel)
theorem n09469 : Solved ⟨8,0x605048221412310f,1,0x0⟩ :=
  fork (s:=⟨8,0x605048221412310f,1,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n09468 : Solved ⟨7,0x5048221412310f,2,0x1000000000000000000000000⟩ :=
  fork (s:=⟨7,0x5048221412310f,2,0x1000000000000000000000000⟩) (includeChild 96 n09469 (noneLeft _)) (by decide +kernel)
theorem n09470 : Solved ⟨7,0x6048221412310f,2,0x0⟩ :=
  fork (s:=⟨7,0x6048221412310f,2,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n09467 : Solved ⟨6,0x48221412310f,3,0x1000100000000000000000000⟩ :=
  fork (s:=⟨6,0x48221412310f,3,0x1000100000000000000000000⟩) (includeChild 80 n09468 (includeChild 96 n09470 (noneLeft _))) (by decide +kernel)
theorem n09472 : Solved ⟨7,0x6050221412310f,2,0x0⟩ :=
  fork (s:=⟨7,0x6050221412310f,2,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n09471 : Solved ⟨6,0x50221412310f,3,0x1000000000000000000000000⟩ :=
  fork (s:=⟨6,0x50221412310f,3,0x1000000000000000000000000⟩) (includeChild 96 n09472 (noneLeft _)) (by decide +kernel)
theorem n09473 : Solved ⟨6,0x60221412310f,3,0x0⟩ :=
  fork (s:=⟨6,0x60221412310f,3,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n09348 : Solved ⟨5,0x221412310f,4,0x1000101160000011000000000⟩ :=
  fork (s:=⟨5,0x221412310f,4,0x1000101160000011000000000⟩) (includeChild 36 n09349 (includeChild 40 n09383 (includeChild 65 n09418 (includeChild 66 n09444 (includeChild 68 n09459 (includeChild 72 n09467 (includeChild 80 n09471 (includeChild 96 n09473 (noneLeft _))))))))) (by decide +kernel)
theorem n09474 : Solved ⟨5,0x241412310f,4,0x1000101160000010000000000⟩ :=
  smaller 0x42310 0x6543120 4 (by decide +kernel)
theorem n09479 : Solved ⟨9,0x48444241281412310f,0,0x1000100000000000000000000⟩ :=
  identify 678 0xfebacd9437268510 0x5213406 (by decide +kernel)
theorem n09480 : Solved ⟨9,0x50444241281412310f,0,0x1000000000000000000000000⟩ :=
  identify 964 0xfedcba9473625810 0x5321064 (by decide +kernel)
theorem n09481 : Solved ⟨9,0x60444241281412310f,0,0x0⟩ :=
  identify 888 0xdcefba9432876510 0x3452106 (by decide +kernel)
theorem n09478 : Solved ⟨8,0x444241281412310f,1,0x1000101000000000000000000⟩ :=
  fork (s:=⟨8,0x444241281412310f,1,0x1000101000000000000000000⟩) (includeChild 72 n09479 (includeChild 80 n09480 (includeChild 96 n09481 (noneLeft _)))) (by decide +kernel)
theorem n09483 : Solved ⟨9,0x50484241281412310f,0,0x1000000000000000000000000⟩ :=
  identify 660 0xfecbad9436275810 0x5213064 (by decide +kernel)
theorem n09484 : Solved ⟨9,0x60484241281412310f,0,0x0⟩ :=
  identify 887 0xcbfead9348267510 0x2541306 (by decide +kernel)
theorem n09482 : Solved ⟨8,0x484241281412310f,1,0x1000100000000000000000000⟩ :=
  fork (s:=⟨8,0x484241281412310f,1,0x1000100000000000000000000⟩) (includeChild 80 n09483 (includeChild 96 n09484 (noneLeft _))) (by decide +kernel)
theorem n09486 : Solved ⟨9,0x60504241281412310f,0,0x0⟩ :=
  identify 1117 0xcbedfa9348625710 0x2351064 (by decide +kernel)
theorem n09485 : Solved ⟨8,0x504241281412310f,1,0x1000000000000000000000000⟩ :=
  fork (s:=⟨8,0x504241281412310f,1,0x1000000000000000000000000⟩) (includeChild 96 n09486 (noneLeft _)) (by decide +kernel)
theorem n09487 : Solved ⟨8,0x604241281412310f,1,0x0⟩ :=
  fork (s:=⟨8,0x604241281412310f,1,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n09477 : Solved ⟨7,0x4241281412310f,2,0x1000101100000000000000000⟩ :=
  fork (s:=⟨7,0x4241281412310f,2,0x1000101100000000000000000⟩) (includeChild 68 n09478 (includeChild 72 n09482 (includeChild 80 n09485 (includeChild 96 n09487 (noneLeft _))))) (by decide +kernel)
theorem n09488 : Solved ⟨7,0x4441281412310f,2,0x1000101000000000000000000⟩ :=
  smaller 0x6542310 0x6543120 6 (by decide +kernel)
theorem n09491 : Solved ⟨9,0x60504841281412310f,0,0x0⟩ :=
  identify 1113 0xdcbafe9324865710 0x2153064 (by decide +kernel)
theorem n09490 : Solved ⟨8,0x504841281412310f,1,0x1000000000000000000000000⟩ :=
  fork (s:=⟨8,0x504841281412310f,1,0x1000000000000000000000000⟩) (includeChild 96 n09491 (noneLeft _)) (by decide +kernel)
theorem n09492 : Solved ⟨8,0x604841281412310f,1,0x0⟩ :=
  fork (s:=⟨8,0x604841281412310f,1,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n09489 : Solved ⟨7,0x4841281412310f,2,0x1000100000000000000000000⟩ :=
  fork (s:=⟨7,0x4841281412310f,2,0x1000100000000000000000000⟩) (includeChild 80 n09490 (includeChild 96 n09492 (noneLeft _))) (by decide +kernel)
theorem n09494 : Solved ⟨8,0x605041281412310f,1,0x0⟩ :=
  fork (s:=⟨8,0x605041281412310f,1,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n09493 : Solved ⟨7,0x5041281412310f,2,0x1000000000000000000000000⟩ :=
  fork (s:=⟨7,0x5041281412310f,2,0x1000000000000000000000000⟩) (includeChild 96 n09494 (noneLeft _)) (by decide +kernel)
theorem n09495 : Solved ⟨7,0x6041281412310f,2,0x0⟩ :=
  fork (s:=⟨7,0x6041281412310f,2,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n09476 : Solved ⟨6,0x41281412310f,3,0x1000101140000000000000000⟩ :=
  fork (s:=⟨6,0x41281412310f,3,0x1000101140000000000000000⟩) (includeChild 66 n09477 (includeChild 68 n09488 (includeChild 72 n09489 (includeChild 80 n09493 (includeChild 96 n09495 (noneLeft _)))))) (by decide +kernel)
theorem n09499 : Solved ⟨9,0x50484442281412310f,0,0x1000000000000000000000000⟩ :=
  identify 1020 0xfea9cbd463527810 0x5021364 (by decide +kernel)
theorem n09500 : Solved ⟨9,0x60484442281412310f,0,0x0⟩ :=
  identify 1047 0xa9fcbde483625710 0x521346 (by decide +kernel)
theorem n09498 : Solved ⟨8,0x484442281412310f,1,0x1000100000000000000000000⟩ :=
  fork (s:=⟨8,0x484442281412310f,1,0x1000100000000000000000000⟩) (includeChild 80 n09499 (includeChild 96 n09500 (noneLeft _))) (by decide +kernel)
theorem n09502 : Solved ⟨9,0x60504442281412310f,0,0x0⟩ :=
  identify 1121 0xeda9fcb486352710 0x3052164 (by decide +kernel)
theorem n09501 : Solved ⟨8,0x504442281412310f,1,0x1000000000000000000000000⟩ :=
  fork (s:=⟨8,0x504442281412310f,1,0x1000000000000000000000000⟩) (includeChild 96 n09502 (noneLeft _)) (by decide +kernel)
theorem n09503 : Solved ⟨8,0x604442281412310f,1,0x0⟩ :=
  fork (s:=⟨8,0x604442281412310f,1,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n09497 : Solved ⟨7,0x4442281412310f,2,0x1000101000000000000000000⟩ :=
  fork (s:=⟨7,0x4442281412310f,2,0x1000101000000000000000000⟩) (includeChild 72 n09498 (includeChild 80 n09501 (includeChild 96 n09503 (noneLeft _)))) (by decide +kernel)
theorem n09506 : Solved ⟨9,0x60504842281412310f,0,0x0⟩ :=
  identify 1118 0xdca9fbe348526710 0x2051364 (by decide +kernel)
theorem n09505 : Solved ⟨8,0x504842281412310f,1,0x1000000000000000000000000⟩ :=
  fork (s:=⟨8,0x504842281412310f,1,0x1000000000000000000000000⟩) (includeChild 96 n09506 (noneLeft _)) (by decide +kernel)
theorem n09507 : Solved ⟨8,0x604842281412310f,1,0x0⟩ :=
  fork (s:=⟨8,0x604842281412310f,1,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n09504 : Solved ⟨7,0x4842281412310f,2,0x1000100000000000000000000⟩ :=
  fork (s:=⟨7,0x4842281412310f,2,0x1000100000000000000000000⟩) (includeChild 80 n09505 (includeChild 96 n09507 (noneLeft _))) (by decide +kernel)
theorem n09509 : Solved ⟨8,0x605042281412310f,1,0x0⟩ :=
  fork (s:=⟨8,0x605042281412310f,1,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n09508 : Solved ⟨7,0x5042281412310f,2,0x1000000000000000000000000⟩ :=
  fork (s:=⟨7,0x5042281412310f,2,0x1000000000000000000000000⟩) (includeChild 96 n09509 (noneLeft _)) (by decide +kernel)
theorem n09510 : Solved ⟨7,0x6042281412310f,2,0x0⟩ :=
  fork (s:=⟨7,0x6042281412310f,2,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n09496 : Solved ⟨6,0x42281412310f,3,0x1000101100000000000000000⟩ :=
  fork (s:=⟨6,0x42281412310f,3,0x1000101100000000000000000⟩) (includeChild 68 n09497 (includeChild 72 n09504 (includeChild 80 n09508 (includeChild 96 n09510 (noneLeft _))))) (by decide +kernel)
theorem n09511 : Solved ⟨6,0x44281412310f,3,0x1000101000000000000000000⟩ :=
  smaller 0x542310 0x6543120 5 (by decide +kernel)
theorem n09514 : Solved ⟨8,0x605048281412310f,1,0x0⟩ :=
  fork (s:=⟨8,0x605048281412310f,1,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n09513 : Solved ⟨7,0x5048281412310f,2,0x1000000000000000000000000⟩ :=
  fork (s:=⟨7,0x5048281412310f,2,0x1000000000000000000000000⟩) (includeChild 96 n09514 (noneLeft _)) (by decide +kernel)
theorem n09515 : Solved ⟨7,0x6048281412310f,2,0x0⟩ :=
  fork (s:=⟨7,0x6048281412310f,2,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n09512 : Solved ⟨6,0x48281412310f,3,0x1000100000000000000000000⟩ :=
  fork (s:=⟨6,0x48281412310f,3,0x1000100000000000000000000⟩) (includeChild 80 n09513 (includeChild 96 n09515 (noneLeft _))) (by decide +kernel)
theorem n09517 : Solved ⟨7,0x6050281412310f,2,0x0⟩ :=
  fork (s:=⟨7,0x6050281412310f,2,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n09516 : Solved ⟨6,0x50281412310f,3,0x1000000000000000000000000⟩ :=
  fork (s:=⟨6,0x50281412310f,3,0x1000000000000000000000000⟩) (includeChild 96 n09517 (noneLeft _)) (by decide +kernel)
theorem n09518 : Solved ⟨6,0x60281412310f,3,0x0⟩ :=
  fork (s:=⟨6,0x60281412310f,3,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n09475 : Solved ⟨5,0x281412310f,4,0x1000101160000000000000000⟩ :=
  fork (s:=⟨5,0x281412310f,4,0x1000101160000000000000000⟩) (includeChild 65 n09476 (includeChild 66 n09496 (includeChild 68 n09511 (includeChild 72 n09512 (includeChild 80 n09516 (includeChild 96 n09518 (noneLeft _))))))) (by decide +kernel)
theorem n09523 : Solved ⟨9,0x50484442411412310f,0,0x1000000000000000000000000⟩ :=
  overfull 6 (by decide +kernel)
theorem n09524 : Solved ⟨9,0x60484442411412310f,0,0x0⟩ :=
  overfull 6 (by decide +kernel)
theorem n09522 : Solved ⟨8,0x484442411412310f,1,0x1000100000000000000000000⟩ :=
  fork (s:=⟨8,0x484442411412310f,1,0x1000100000000000000000000⟩) (includeChild 80 n09523 (includeChild 96 n09524 (noneLeft _))) (by decide +kernel)
theorem n09526 : Solved ⟨9,0x60504442411412310f,0,0x0⟩ :=
  overfull 6 (by decide +kernel)
theorem n09525 : Solved ⟨8,0x504442411412310f,1,0x1000000000000000000000000⟩ :=
  fork (s:=⟨8,0x504442411412310f,1,0x1000000000000000000000000⟩) (includeChild 96 n09526 (noneLeft _)) (by decide +kernel)
theorem n09527 : Solved ⟨8,0x604442411412310f,1,0x0⟩ :=
  fork (s:=⟨8,0x604442411412310f,1,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n09521 : Solved ⟨7,0x4442411412310f,2,0x1000101000000000000000000⟩ :=
  fork (s:=⟨7,0x4442411412310f,2,0x1000101000000000000000000⟩) (includeChild 72 n09522 (includeChild 80 n09525 (includeChild 96 n09527 (noneLeft _)))) (by decide +kernel)
theorem n09530 : Solved ⟨9,0x60504842411412310f,0,0x0⟩ :=
  overfull 6 (by decide +kernel)
theorem n09529 : Solved ⟨8,0x504842411412310f,1,0x1000000000000000000000000⟩ :=
  fork (s:=⟨8,0x504842411412310f,1,0x1000000000000000000000000⟩) (includeChild 96 n09530 (noneLeft _)) (by decide +kernel)
theorem n09531 : Solved ⟨8,0x604842411412310f,1,0x0⟩ :=
  fork (s:=⟨8,0x604842411412310f,1,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n09528 : Solved ⟨7,0x4842411412310f,2,0x1000100000000000000000000⟩ :=
  fork (s:=⟨7,0x4842411412310f,2,0x1000100000000000000000000⟩) (includeChild 80 n09529 (includeChild 96 n09531 (noneLeft _))) (by decide +kernel)
theorem n09533 : Solved ⟨8,0x605042411412310f,1,0x0⟩ :=
  fork (s:=⟨8,0x605042411412310f,1,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n09532 : Solved ⟨7,0x5042411412310f,2,0x1000000000000000000000000⟩ :=
  fork (s:=⟨7,0x5042411412310f,2,0x1000000000000000000000000⟩) (includeChild 96 n09533 (noneLeft _)) (by decide +kernel)
theorem n09534 : Solved ⟨7,0x6042411412310f,2,0x0⟩ :=
  fork (s:=⟨7,0x6042411412310f,2,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n09520 : Solved ⟨6,0x42411412310f,3,0x1000101100000000000000000⟩ :=
  fork (s:=⟨6,0x42411412310f,3,0x1000101100000000000000000⟩) (includeChild 68 n09521 (includeChild 72 n09528 (includeChild 80 n09532 (includeChild 96 n09534 (noneLeft _))))) (by decide +kernel)
theorem n09535 : Solved ⟨6,0x44411412310f,3,0x1000101000000000000000000⟩ :=
  smaller 0x542310 0x6543120 5 (by decide +kernel)
theorem n09538 : Solved ⟨8,0x605048411412310f,1,0x0⟩ :=
  fork (s:=⟨8,0x605048411412310f,1,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n09537 : Solved ⟨7,0x5048411412310f,2,0x1000000000000000000000000⟩ :=
  fork (s:=⟨7,0x5048411412310f,2,0x1000000000000000000000000⟩) (includeChild 96 n09538 (noneLeft _)) (by decide +kernel)
theorem n09539 : Solved ⟨7,0x6048411412310f,2,0x0⟩ :=
  fork (s:=⟨7,0x6048411412310f,2,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n09536 : Solved ⟨6,0x48411412310f,3,0x1000100000000000000000000⟩ :=
  fork (s:=⟨6,0x48411412310f,3,0x1000100000000000000000000⟩) (includeChild 80 n09537 (includeChild 96 n09539 (noneLeft _))) (by decide +kernel)
theorem n09541 : Solved ⟨7,0x6050411412310f,2,0x0⟩ :=
  fork (s:=⟨7,0x6050411412310f,2,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n09540 : Solved ⟨6,0x50411412310f,3,0x1000000000000000000000000⟩ :=
  fork (s:=⟨6,0x50411412310f,3,0x1000000000000000000000000⟩) (includeChild 96 n09541 (noneLeft _)) (by decide +kernel)
theorem n09542 : Solved ⟨6,0x60411412310f,3,0x0⟩ :=
  fork (s:=⟨6,0x60411412310f,3,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n09519 : Solved ⟨5,0x411412310f,4,0x1000101140000000000000000⟩ :=
  fork (s:=⟨5,0x411412310f,4,0x1000101140000000000000000⟩) (includeChild 66 n09520 (includeChild 68 n09535 (includeChild 72 n09536 (includeChild 80 n09540 (includeChild 96 n09542 (noneLeft _)))))) (by decide +kernel)
theorem n09547 : Solved ⟨9,0x60504844421412310f,0,0x0⟩ :=
  overfull 6 (by decide +kernel)
theorem n09546 : Solved ⟨8,0x504844421412310f,1,0x1000000000000000000000000⟩ :=
  fork (s:=⟨8,0x504844421412310f,1,0x1000000000000000000000000⟩) (includeChild 96 n09547 (noneLeft _)) (by decide +kernel)
theorem n09548 : Solved ⟨8,0x604844421412310f,1,0x0⟩ :=
  fork (s:=⟨8,0x604844421412310f,1,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n09545 : Solved ⟨7,0x4844421412310f,2,0x1000100000000000000000000⟩ :=
  fork (s:=⟨7,0x4844421412310f,2,0x1000100000000000000000000⟩) (includeChild 80 n09546 (includeChild 96 n09548 (noneLeft _))) (by decide +kernel)
theorem n09550 : Solved ⟨8,0x605044421412310f,1,0x0⟩ :=
  fork (s:=⟨8,0x605044421412310f,1,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n09549 : Solved ⟨7,0x5044421412310f,2,0x1000000000000000000000000⟩ :=
  fork (s:=⟨7,0x5044421412310f,2,0x1000000000000000000000000⟩) (includeChild 96 n09550 (noneLeft _)) (by decide +kernel)
theorem n09551 : Solved ⟨7,0x6044421412310f,2,0x0⟩ :=
  fork (s:=⟨7,0x6044421412310f,2,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n09544 : Solved ⟨6,0x44421412310f,3,0x1000101000000000000000000⟩ :=
  fork (s:=⟨6,0x44421412310f,3,0x1000101000000000000000000⟩) (includeChild 72 n09545 (includeChild 80 n09549 (includeChild 96 n09551 (noneLeft _)))) (by decide +kernel)
theorem n09554 : Solved ⟨8,0x605048421412310f,1,0x0⟩ :=
  fork (s:=⟨8,0x605048421412310f,1,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n09553 : Solved ⟨7,0x5048421412310f,2,0x1000000000000000000000000⟩ :=
  fork (s:=⟨7,0x5048421412310f,2,0x1000000000000000000000000⟩) (includeChild 96 n09554 (noneLeft _)) (by decide +kernel)
theorem n09555 : Solved ⟨7,0x6048421412310f,2,0x0⟩ :=
  fork (s:=⟨7,0x6048421412310f,2,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n09552 : Solved ⟨6,0x48421412310f,3,0x1000100000000000000000000⟩ :=
  fork (s:=⟨6,0x48421412310f,3,0x1000100000000000000000000⟩) (includeChild 80 n09553 (includeChild 96 n09555 (noneLeft _))) (by decide +kernel)
theorem n09557 : Solved ⟨7,0x6050421412310f,2,0x0⟩ :=
  fork (s:=⟨7,0x6050421412310f,2,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n09556 : Solved ⟨6,0x50421412310f,3,0x1000000000000000000000000⟩ :=
  fork (s:=⟨6,0x50421412310f,3,0x1000000000000000000000000⟩) (includeChild 96 n09557 (noneLeft _)) (by decide +kernel)
theorem n09558 : Solved ⟨6,0x60421412310f,3,0x0⟩ :=
  fork (s:=⟨6,0x60421412310f,3,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n09543 : Solved ⟨5,0x421412310f,4,0x1000101100000000000000000⟩ :=
  fork (s:=⟨5,0x421412310f,4,0x1000101100000000000000000⟩) (includeChild 68 n09544 (includeChild 72 n09552 (includeChild 80 n09556 (includeChild 96 n09558 (noneLeft _))))) (by decide +kernel)
theorem n09559 : Solved ⟨5,0x441412310f,4,0x1000101000000000000000000⟩ :=
  smaller 0x42310 0x6543120 4 (by decide +kernel)
theorem n09562 : Solved ⟨7,0x6050481412310f,2,0x0⟩ :=
  fork (s:=⟨7,0x6050481412310f,2,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n09561 : Solved ⟨6,0x50481412310f,3,0x1000000000000000000000000⟩ :=
  fork (s:=⟨6,0x50481412310f,3,0x1000000000000000000000000⟩) (includeChild 96 n09562 (noneLeft _)) (by decide +kernel)
theorem n09563 : Solved ⟨6,0x60481412310f,3,0x0⟩ :=
  fork (s:=⟨6,0x60481412310f,3,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n09560 : Solved ⟨5,0x481412310f,4,0x1000100000000000000000000⟩ :=
  fork (s:=⟨5,0x481412310f,4,0x1000100000000000000000000⟩) (includeChild 80 n09561 (includeChild 96 n09563 (noneLeft _))) (by decide +kernel)
theorem n09565 : Solved ⟨6,0x60501412310f,3,0x0⟩ :=
  fork (s:=⟨6,0x60501412310f,3,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n09564 : Solved ⟨5,0x501412310f,4,0x1000000000000000000000000⟩ :=
  fork (s:=⟨5,0x501412310f,4,0x1000000000000000000000000⟩) (includeChild 96 n09565 (noneLeft _)) (by decide +kernel)
theorem n09566 : Solved ⟨5,0x601412310f,4,0x0⟩ :=
  fork (s:=⟨5,0x601412310f,4,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n09260 : Solved ⟨4,0x1412310f,5,0x1000101160000011401000000⟩ :=
  fork (s:=⟨4,0x1412310f,5,0x1000101160000011401000000⟩) (includeChild 24 n09261 (includeChild 34 n09348 (includeChild 36 n09474 (includeChild 40 n09475 (includeChild 65 n09519 (includeChild 66 n09543 (includeChild 68 n09559 (includeChild 72 n09560 (includeChild 80 n09564 (includeChild 96 n09566 (noneLeft _))))))))))) (by decide +kernel)
theorem n09567 : Solved ⟨4,0x1812310f,5,0x1000101160000011400000000⟩ :=
  smaller 0x3210 0x6542310 3 (by decide +kernel)
theorem n09569 : Solved ⟨5,0x242212310f,4,0x1000101160000010000000000⟩ :=
  smaller 0x24310 0x6453210 3 (by decide +kernel)
theorem n09570 : Solved ⟨5,0x282212310f,4,0x1000101160000000000000000⟩ :=
  smaller 0x24310 0x6453210 3 (by decide +kernel)
theorem n09575 : Solved ⟨9,0x50484442412212310f,0,0x1000000000000000000000000⟩ :=
  overfull 6 (by decide +kernel)
theorem n09576 : Solved ⟨9,0x60484442412212310f,0,0x0⟩ :=
  overfull 6 (by decide +kernel)
theorem n09574 : Solved ⟨8,0x484442412212310f,1,0x1000100000000000000000000⟩ :=
  fork (s:=⟨8,0x484442412212310f,1,0x1000100000000000000000000⟩) (includeChild 80 n09575 (includeChild 96 n09576 (noneLeft _))) (by decide +kernel)
theorem n09578 : Solved ⟨9,0x60504442412212310f,0,0x0⟩ :=
  overfull 6 (by decide +kernel)
theorem n09577 : Solved ⟨8,0x504442412212310f,1,0x1000000000000000000000000⟩ :=
  fork (s:=⟨8,0x504442412212310f,1,0x1000000000000000000000000⟩) (includeChild 96 n09578 (noneLeft _)) (by decide +kernel)
theorem n09579 : Solved ⟨8,0x604442412212310f,1,0x0⟩ :=
  smaller 0x76542310 0x6453210 7 (by decide +kernel)
theorem n09573 : Solved ⟨7,0x4442412212310f,2,0x1000101000000000000000000⟩ :=
  fork (s:=⟨7,0x4442412212310f,2,0x1000101000000000000000000⟩) (includeChild 72 n09574 (includeChild 80 n09577 (includeChild 96 n09579 (noneLeft _)))) (by decide +kernel)
theorem n09580 : Solved ⟨7,0x4842412212310f,2,0x1000100000000000000000000⟩ :=
  smaller 0x6543210 0x6542310 6 (by decide +kernel)
theorem n09582 : Solved ⟨8,0x605042412212310f,1,0x0⟩ :=
  fork (s:=⟨8,0x605042412212310f,1,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n09581 : Solved ⟨7,0x5042412212310f,2,0x1000000000000000000000000⟩ :=
  fork (s:=⟨7,0x5042412212310f,2,0x1000000000000000000000000⟩) (includeChild 96 n09582 (noneLeft _)) (by decide +kernel)
theorem n09583 : Solved ⟨7,0x6042412212310f,2,0x0⟩ :=
  smaller 0x6542310 0x6453210 6 (by decide +kernel)
theorem n09572 : Solved ⟨6,0x42412212310f,3,0x1000101100000000000000000⟩ :=
  fork (s:=⟨6,0x42412212310f,3,0x1000101100000000000000000⟩) (includeChild 68 n09573 (includeChild 72 n09580 (includeChild 80 n09581 (includeChild 96 n09583 (noneLeft _))))) (by decide +kernel)
theorem n09587 : Solved ⟨9,0x60504844412212310f,0,0x0⟩ :=
  overfull 6 (by decide +kernel)
theorem n09586 : Solved ⟨8,0x504844412212310f,1,0x1000000000000000000000000⟩ :=
  fork (s:=⟨8,0x504844412212310f,1,0x1000000000000000000000000⟩) (includeChild 96 n09587 (noneLeft _)) (by decide +kernel)
theorem n09588 : Solved ⟨8,0x604844412212310f,1,0x0⟩ :=
  smaller 0x76542310 0x6453210 7 (by decide +kernel)
theorem n09585 : Solved ⟨7,0x4844412212310f,2,0x1000100000000000000000000⟩ :=
  fork (s:=⟨7,0x4844412212310f,2,0x1000100000000000000000000⟩) (includeChild 80 n09586 (includeChild 96 n09588 (noneLeft _))) (by decide +kernel)
theorem n09590 : Solved ⟨8,0x605044412212310f,1,0x0⟩ :=
  fork (s:=⟨8,0x605044412212310f,1,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n09589 : Solved ⟨7,0x5044412212310f,2,0x1000000000000000000000000⟩ :=
  fork (s:=⟨7,0x5044412212310f,2,0x1000000000000000000000000⟩) (includeChild 96 n09590 (noneLeft _)) (by decide +kernel)
theorem n09591 : Solved ⟨7,0x6044412212310f,2,0x0⟩ :=
  smaller 0x6542310 0x6453210 6 (by decide +kernel)
theorem n09584 : Solved ⟨6,0x44412212310f,3,0x1000101000000000000000000⟩ :=
  fork (s:=⟨6,0x44412212310f,3,0x1000101000000000000000000⟩) (includeChild 72 n09585 (includeChild 80 n09589 (includeChild 96 n09591 (noneLeft _)))) (by decide +kernel)
theorem n09592 : Solved ⟨6,0x48412212310f,3,0x1000100000000000000000000⟩ :=
  smaller 0x543210 0x6542310 5 (by decide +kernel)
theorem n09594 : Solved ⟨7,0x6050412212310f,2,0x0⟩ :=
  fork (s:=⟨7,0x6050412212310f,2,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n09593 : Solved ⟨6,0x50412212310f,3,0x1000000000000000000000000⟩ :=
  fork (s:=⟨6,0x50412212310f,3,0x1000000000000000000000000⟩) (includeChild 96 n09594 (noneLeft _)) (by decide +kernel)
theorem n09595 : Solved ⟨6,0x60412212310f,3,0x0⟩ :=
  smaller 0x542310 0x6453210 5 (by decide +kernel)
theorem n09571 : Solved ⟨5,0x412212310f,4,0x1000101140000000000000000⟩ :=
  fork (s:=⟨5,0x412212310f,4,0x1000101140000000000000000⟩) (includeChild 66 n09572 (includeChild 68 n09584 (includeChild 72 n09592 (includeChild 80 n09593 (includeChild 96 n09595 (noneLeft _)))))) (by decide +kernel)
theorem n09600 : Solved ⟨9,0x60504844422212310f,0,0x0⟩ :=
  overfull 6 (by decide +kernel)
theorem n09599 : Solved ⟨8,0x504844422212310f,1,0x1000000000000000000000000⟩ :=
  fork (s:=⟨8,0x504844422212310f,1,0x1000000000000000000000000⟩) (includeChild 96 n09600 (noneLeft _)) (by decide +kernel)
theorem n09601 : Solved ⟨8,0x604844422212310f,1,0x0⟩ :=
  smaller 0x76542310 0x6453210 7 (by decide +kernel)
theorem n09598 : Solved ⟨7,0x4844422212310f,2,0x1000100000000000000000000⟩ :=
  fork (s:=⟨7,0x4844422212310f,2,0x1000100000000000000000000⟩) (includeChild 80 n09599 (includeChild 96 n09601 (noneLeft _))) (by decide +kernel)
theorem n09603 : Solved ⟨8,0x605044422212310f,1,0x0⟩ :=
  fork (s:=⟨8,0x605044422212310f,1,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n09602 : Solved ⟨7,0x5044422212310f,2,0x1000000000000000000000000⟩ :=
  fork (s:=⟨7,0x5044422212310f,2,0x1000000000000000000000000⟩) (includeChild 96 n09603 (noneLeft _)) (by decide +kernel)
theorem n09604 : Solved ⟨7,0x6044422212310f,2,0x0⟩ :=
  smaller 0x6542310 0x6453210 6 (by decide +kernel)
theorem n09597 : Solved ⟨6,0x44422212310f,3,0x1000101000000000000000000⟩ :=
  fork (s:=⟨6,0x44422212310f,3,0x1000101000000000000000000⟩) (includeChild 72 n09598 (includeChild 80 n09602 (includeChild 96 n09604 (noneLeft _)))) (by decide +kernel)
theorem n09605 : Solved ⟨6,0x48422212310f,3,0x1000100000000000000000000⟩ :=
  smaller 0x543210 0x6542310 5 (by decide +kernel)
theorem n09607 : Solved ⟨7,0x6050422212310f,2,0x0⟩ :=
  fork (s:=⟨7,0x6050422212310f,2,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n09606 : Solved ⟨6,0x50422212310f,3,0x1000000000000000000000000⟩ :=
  fork (s:=⟨6,0x50422212310f,3,0x1000000000000000000000000⟩) (includeChild 96 n09607 (noneLeft _)) (by decide +kernel)
theorem n09608 : Solved ⟨6,0x60422212310f,3,0x0⟩ :=
  smaller 0x542310 0x6453210 5 (by decide +kernel)
theorem n09596 : Solved ⟨5,0x422212310f,4,0x1000101100000000000000000⟩ :=
  fork (s:=⟨5,0x422212310f,4,0x1000101100000000000000000⟩) (includeChild 68 n09597 (includeChild 72 n09605 (includeChild 80 n09606 (includeChild 96 n09608 (noneLeft _))))) (by decide +kernel)
theorem n09612 : Solved ⟨8,0x605048442212310f,1,0x0⟩ :=
  fork (s:=⟨8,0x605048442212310f,1,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n09611 : Solved ⟨7,0x5048442212310f,2,0x1000000000000000000000000⟩ :=
  fork (s:=⟨7,0x5048442212310f,2,0x1000000000000000000000000⟩) (includeChild 96 n09612 (noneLeft _)) (by decide +kernel)
theorem n09613 : Solved ⟨7,0x6048442212310f,2,0x0⟩ :=
  smaller 0x6542310 0x6453210 6 (by decide +kernel)
theorem n09610 : Solved ⟨6,0x48442212310f,3,0x1000100000000000000000000⟩ :=
  fork (s:=⟨6,0x48442212310f,3,0x1000100000000000000000000⟩) (includeChild 80 n09611 (includeChild 96 n09613 (noneLeft _))) (by decide +kernel)
theorem n09615 : Solved ⟨7,0x6050442212310f,2,0x0⟩ :=
  fork (s:=⟨7,0x6050442212310f,2,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n09614 : Solved ⟨6,0x50442212310f,3,0x1000000000000000000000000⟩ :=
  fork (s:=⟨6,0x50442212310f,3,0x1000000000000000000000000⟩) (includeChild 96 n09615 (noneLeft _)) (by decide +kernel)
theorem n09616 : Solved ⟨6,0x60442212310f,3,0x0⟩ :=
  smaller 0x542310 0x6453210 5 (by decide +kernel)
theorem n09609 : Solved ⟨5,0x442212310f,4,0x1000101000000000000000000⟩ :=
  fork (s:=⟨5,0x442212310f,4,0x1000101000000000000000000⟩) (includeChild 72 n09610 (includeChild 80 n09614 (includeChild 96 n09616 (noneLeft _)))) (by decide +kernel)
theorem n09617 : Solved ⟨5,0x482212310f,4,0x1000100000000000000000000⟩ :=
  smaller 0x43210 0x6542310 4 (by decide +kernel)
theorem n09619 : Solved ⟨6,0x60502212310f,3,0x0⟩ :=
  fork (s:=⟨6,0x60502212310f,3,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n09618 : Solved ⟨5,0x502212310f,4,0x1000000000000000000000000⟩ :=
  fork (s:=⟨5,0x502212310f,4,0x1000000000000000000000000⟩) (includeChild 96 n09619 (noneLeft _)) (by decide +kernel)
theorem n09620 : Solved ⟨5,0x602212310f,4,0x0⟩ :=
  smaller 0x42310 0x6453210 4 (by decide +kernel)
theorem n09568 : Solved ⟨4,0x2212310f,5,0x1000101160000011000000000⟩ :=
  fork (s:=⟨4,0x2212310f,5,0x1000101160000011000000000⟩) (includeChild 36 n09569 (includeChild 40 n09570 (includeChild 65 n09571 (includeChild 66 n09596 (includeChild 68 n09609 (includeChild 72 n09617 (includeChild 80 n09618 (includeChild 96 n09620 (noneLeft _))))))))) (by decide +kernel)
theorem n09622 : Solved ⟨5,0x282412310f,4,0x1000101160000000000000000⟩ :=
  smaller 0x24310 0x6453120 3 (by decide +kernel)
theorem n09627 : Solved ⟨9,0x50484442412412310f,0,0x1000000000000000000000000⟩ :=
  overfull 6 (by decide +kernel)
theorem n09628 : Solved ⟨9,0x60484442412412310f,0,0x0⟩ :=
  overfull 6 (by decide +kernel)
theorem n09626 : Solved ⟨8,0x484442412412310f,1,0x1000100000000000000000000⟩ :=
  fork (s:=⟨8,0x484442412412310f,1,0x1000100000000000000000000⟩) (includeChild 80 n09627 (includeChild 96 n09628 (noneLeft _))) (by decide +kernel)
theorem n09630 : Solved ⟨9,0x60504442412412310f,0,0x0⟩ :=
  overfull 6 (by decide +kernel)
theorem n09629 : Solved ⟨8,0x504442412412310f,1,0x1000000000000000000000000⟩ :=
  fork (s:=⟨8,0x504442412412310f,1,0x1000000000000000000000000⟩) (includeChild 96 n09630 (noneLeft _)) (by decide +kernel)
theorem n09631 : Solved ⟨8,0x604442412412310f,1,0x0⟩ :=
  smaller 0x75642310 0x6453120 7 (by decide +kernel)
theorem n09625 : Solved ⟨7,0x4442412412310f,2,0x1000101000000000000000000⟩ :=
  fork (s:=⟨7,0x4442412412310f,2,0x1000101000000000000000000⟩) (includeChild 72 n09626 (includeChild 80 n09629 (includeChild 96 n09631 (noneLeft _)))) (by decide +kernel)
theorem n09634 : Solved ⟨9,0x60504842412412310f,0,0x0⟩ :=
  overfull 6 (by decide +kernel)
theorem n09633 : Solved ⟨8,0x504842412412310f,1,0x1000000000000000000000000⟩ :=
  fork (s:=⟨8,0x504842412412310f,1,0x1000000000000000000000000⟩) (includeChild 96 n09634 (noneLeft _)) (by decide +kernel)
theorem n09635 : Solved ⟨8,0x604842412412310f,1,0x0⟩ :=
  fork (s:=⟨8,0x604842412412310f,1,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n09632 : Solved ⟨7,0x4842412412310f,2,0x1000100000000000000000000⟩ :=
  fork (s:=⟨7,0x4842412412310f,2,0x1000100000000000000000000⟩) (includeChild 80 n09633 (includeChild 96 n09635 (noneLeft _))) (by decide +kernel)
theorem n09637 : Solved ⟨8,0x605042412412310f,1,0x0⟩ :=
  fork (s:=⟨8,0x605042412412310f,1,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n09636 : Solved ⟨7,0x5042412412310f,2,0x1000000000000000000000000⟩ :=
  fork (s:=⟨7,0x5042412412310f,2,0x1000000000000000000000000⟩) (includeChild 96 n09637 (noneLeft _)) (by decide +kernel)
theorem n09638 : Solved ⟨7,0x6042412412310f,2,0x0⟩ :=
  fork (s:=⟨7,0x6042412412310f,2,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n09624 : Solved ⟨6,0x42412412310f,3,0x1000101100000000000000000⟩ :=
  fork (s:=⟨6,0x42412412310f,3,0x1000101100000000000000000⟩) (includeChild 68 n09625 (includeChild 72 n09632 (includeChild 80 n09636 (includeChild 96 n09638 (noneLeft _))))) (by decide +kernel)
theorem n09639 : Solved ⟨6,0x44412412310f,3,0x1000101000000000000000000⟩ :=
  smaller 0x542310 0x6453120 5 (by decide +kernel)
theorem n09642 : Solved ⟨8,0x605048412412310f,1,0x0⟩ :=
  fork (s:=⟨8,0x605048412412310f,1,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n09641 : Solved ⟨7,0x5048412412310f,2,0x1000000000000000000000000⟩ :=
  fork (s:=⟨7,0x5048412412310f,2,0x1000000000000000000000000⟩) (includeChild 96 n09642 (noneLeft _)) (by decide +kernel)
theorem n09643 : Solved ⟨7,0x6048412412310f,2,0x0⟩ :=
  smaller 0x6542310 0x6453120 6 (by decide +kernel)
theorem n09640 : Solved ⟨6,0x48412412310f,3,0x1000100000000000000000000⟩ :=
  fork (s:=⟨6,0x48412412310f,3,0x1000100000000000000000000⟩) (includeChild 80 n09641 (includeChild 96 n09643 (noneLeft _))) (by decide +kernel)
theorem n09645 : Solved ⟨7,0x6050412412310f,2,0x0⟩ :=
  fork (s:=⟨7,0x6050412412310f,2,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n09644 : Solved ⟨6,0x50412412310f,3,0x1000000000000000000000000⟩ :=
  fork (s:=⟨6,0x50412412310f,3,0x1000000000000000000000000⟩) (includeChild 96 n09645 (noneLeft _)) (by decide +kernel)
theorem n09646 : Solved ⟨6,0x60412412310f,3,0x0⟩ :=
  smaller 0x542310 0x6453120 5 (by decide +kernel)
theorem n09623 : Solved ⟨5,0x412412310f,4,0x1000101140000000000000000⟩ :=
  fork (s:=⟨5,0x412412310f,4,0x1000101140000000000000000⟩) (includeChild 66 n09624 (includeChild 68 n09639 (includeChild 72 n09640 (includeChild 80 n09644 (includeChild 96 n09646 (noneLeft _)))))) (by decide +kernel)
theorem n09651 : Solved ⟨9,0x60504844422412310f,0,0x0⟩ :=
  overfull 6 (by decide +kernel)
theorem n09650 : Solved ⟨8,0x504844422412310f,1,0x1000000000000000000000000⟩ :=
  fork (s:=⟨8,0x504844422412310f,1,0x1000000000000000000000000⟩) (includeChild 96 n09651 (noneLeft _)) (by decide +kernel)
theorem n09652 : Solved ⟨8,0x604844422412310f,1,0x0⟩ :=
  smaller 0x76452310 0x6453120 7 (by decide +kernel)
theorem n09649 : Solved ⟨7,0x4844422412310f,2,0x1000100000000000000000000⟩ :=
  fork (s:=⟨7,0x4844422412310f,2,0x1000100000000000000000000⟩) (includeChild 80 n09650 (includeChild 96 n09652 (noneLeft _))) (by decide +kernel)
theorem n09654 : Solved ⟨8,0x605044422412310f,1,0x0⟩ :=
  fork (s:=⟨8,0x605044422412310f,1,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n09653 : Solved ⟨7,0x5044422412310f,2,0x1000000000000000000000000⟩ :=
  fork (s:=⟨7,0x5044422412310f,2,0x1000000000000000000000000⟩) (includeChild 96 n09654 (noneLeft _)) (by decide +kernel)
theorem n09655 : Solved ⟨7,0x6044422412310f,2,0x0⟩ :=
  smaller 0x6452310 0x6453120 6 (by decide +kernel)
theorem n09648 : Solved ⟨6,0x44422412310f,3,0x1000101000000000000000000⟩ :=
  fork (s:=⟨6,0x44422412310f,3,0x1000101000000000000000000⟩) (includeChild 72 n09649 (includeChild 80 n09653 (includeChild 96 n09655 (noneLeft _)))) (by decide +kernel)
theorem n09658 : Solved ⟨8,0x605048422412310f,1,0x0⟩ :=
  fork (s:=⟨8,0x605048422412310f,1,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n09657 : Solved ⟨7,0x5048422412310f,2,0x1000000000000000000000000⟩ :=
  fork (s:=⟨7,0x5048422412310f,2,0x1000000000000000000000000⟩) (includeChild 96 n09658 (noneLeft _)) (by decide +kernel)
theorem n09659 : Solved ⟨7,0x6048422412310f,2,0x0⟩ :=
  fork (s:=⟨7,0x6048422412310f,2,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n09656 : Solved ⟨6,0x48422412310f,3,0x1000100000000000000000000⟩ :=
  fork (s:=⟨6,0x48422412310f,3,0x1000100000000000000000000⟩) (includeChild 80 n09657 (includeChild 96 n09659 (noneLeft _))) (by decide +kernel)
theorem n09661 : Solved ⟨7,0x6050422412310f,2,0x0⟩ :=
  fork (s:=⟨7,0x6050422412310f,2,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n09660 : Solved ⟨6,0x50422412310f,3,0x1000000000000000000000000⟩ :=
  fork (s:=⟨6,0x50422412310f,3,0x1000000000000000000000000⟩) (includeChild 96 n09661 (noneLeft _)) (by decide +kernel)
theorem n09662 : Solved ⟨6,0x60422412310f,3,0x0⟩ :=
  fork (s:=⟨6,0x60422412310f,3,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n09647 : Solved ⟨5,0x422412310f,4,0x1000101100000000000000000⟩ :=
  fork (s:=⟨5,0x422412310f,4,0x1000101100000000000000000⟩) (includeChild 68 n09648 (includeChild 72 n09656 (includeChild 80 n09660 (includeChild 96 n09662 (noneLeft _))))) (by decide +kernel)
theorem n09663 : Solved ⟨5,0x442412310f,4,0x1000101000000000000000000⟩ :=
  smaller 0x42310 0x6453120 4 (by decide +kernel)
theorem n09666 : Solved ⟨7,0x6050482412310f,2,0x0⟩ :=
  fork (s:=⟨7,0x6050482412310f,2,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n09665 : Solved ⟨6,0x50482412310f,3,0x1000000000000000000000000⟩ :=
  fork (s:=⟨6,0x50482412310f,3,0x1000000000000000000000000⟩) (includeChild 96 n09666 (noneLeft _)) (by decide +kernel)
theorem n09667 : Solved ⟨6,0x60482412310f,3,0x0⟩ :=
  smaller 0x542310 0x6453120 5 (by decide +kernel)
theorem n09664 : Solved ⟨5,0x482412310f,4,0x1000100000000000000000000⟩ :=
  fork (s:=⟨5,0x482412310f,4,0x1000100000000000000000000⟩) (includeChild 80 n09665 (includeChild 96 n09667 (noneLeft _))) (by decide +kernel)
theorem n09669 : Solved ⟨6,0x60502412310f,3,0x0⟩ :=
  fork (s:=⟨6,0x60502412310f,3,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n09668 : Solved ⟨5,0x502412310f,4,0x1000000000000000000000000⟩ :=
  fork (s:=⟨5,0x502412310f,4,0x1000000000000000000000000⟩) (includeChild 96 n09669 (noneLeft _)) (by decide +kernel)
theorem n09670 : Solved ⟨5,0x602412310f,4,0x0⟩ :=
  smaller 0x42310 0x6453120 4 (by decide +kernel)
theorem n09621 : Solved ⟨4,0x2412310f,5,0x1000101160000010000000000⟩ :=
  fork (s:=⟨4,0x2412310f,5,0x1000101160000010000000000⟩) (includeChild 40 n09622 (includeChild 65 n09623 (includeChild 66 n09647 (includeChild 68 n09663 (includeChild 72 n09664 (includeChild 80 n09668 (includeChild 96 n09670 (noneLeft _)))))))) (by decide +kernel)
theorem n09671 : Solved ⟨4,0x2812310f,5,0x1000101160000000000000000⟩ :=
  smaller 0x3210 0x6542310 3 (by decide +kernel)
theorem n09676 : Solved ⟨8,0x504844424112310f,1,0x1000000000000000000000000⟩ :=
  overfull 6 (by decide +kernel)
theorem n09677 : Solved ⟨8,0x604844424112310f,1,0x0⟩ :=
  overfull 6 (by decide +kernel)
theorem n09675 : Solved ⟨7,0x4844424112310f,2,0x1000100000000000000000000⟩ :=
  fork (s:=⟨7,0x4844424112310f,2,0x1000100000000000000000000⟩) (includeChild 80 n09676 (includeChild 96 n09677 (noneLeft _))) (by decide +kernel)
theorem n09679 : Solved ⟨8,0x605044424112310f,1,0x0⟩ :=
  overfull 6 (by decide +kernel)
theorem n09678 : Solved ⟨7,0x5044424112310f,2,0x1000000000000000000000000⟩ :=
  fork (s:=⟨7,0x5044424112310f,2,0x1000000000000000000000000⟩) (includeChild 96 n09679 (noneLeft _)) (by decide +kernel)
theorem n09680 : Solved ⟨7,0x6044424112310f,2,0x0⟩ :=
  fork (s:=⟨7,0x6044424112310f,2,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n09674 : Solved ⟨6,0x44424112310f,3,0x1000101000000000000000000⟩ :=
  fork (s:=⟨6,0x44424112310f,3,0x1000101000000000000000000⟩) (includeChild 72 n09675 (includeChild 80 n09678 (includeChild 96 n09680 (noneLeft _)))) (by decide +kernel)
theorem n09681 : Solved ⟨6,0x48424112310f,3,0x1000100000000000000000000⟩ :=
  smaller 0x543210 0x6542310 5 (by decide +kernel)
theorem n09683 : Solved ⟨7,0x6050424112310f,2,0x0⟩ :=
  fork (s:=⟨7,0x6050424112310f,2,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n09682 : Solved ⟨6,0x50424112310f,3,0x1000000000000000000000000⟩ :=
  fork (s:=⟨6,0x50424112310f,3,0x1000000000000000000000000⟩) (includeChild 96 n09683 (noneLeft _)) (by decide +kernel)
theorem n09684 : Solved ⟨6,0x60424112310f,3,0x0⟩ :=
  fork (s:=⟨6,0x60424112310f,3,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n09673 : Solved ⟨5,0x424112310f,4,0x1000101100000000000000000⟩ :=
  fork (s:=⟨5,0x424112310f,4,0x1000101100000000000000000⟩) (includeChild 68 n09674 (includeChild 72 n09681 (includeChild 80 n09682 (includeChild 96 n09684 (noneLeft _))))) (by decide +kernel)
theorem n09688 : Solved ⟨8,0x605048444112310f,1,0x0⟩ :=
  overfull 6 (by decide +kernel)
theorem n09687 : Solved ⟨7,0x5048444112310f,2,0x1000000000000000000000000⟩ :=
  fork (s:=⟨7,0x5048444112310f,2,0x1000000000000000000000000⟩) (includeChild 96 n09688 (noneLeft _)) (by decide +kernel)
theorem n09689 : Solved ⟨7,0x6048444112310f,2,0x0⟩ :=
  fork (s:=⟨7,0x6048444112310f,2,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n09686 : Solved ⟨6,0x48444112310f,3,0x1000100000000000000000000⟩ :=
  fork (s:=⟨6,0x48444112310f,3,0x1000100000000000000000000⟩) (includeChild 80 n09687 (includeChild 96 n09689 (noneLeft _))) (by decide +kernel)
theorem n09691 : Solved ⟨7,0x6050444112310f,2,0x0⟩ :=
  fork (s:=⟨7,0x6050444112310f,2,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n09690 : Solved ⟨6,0x50444112310f,3,0x1000000000000000000000000⟩ :=
  fork (s:=⟨6,0x50444112310f,3,0x1000000000000000000000000⟩) (includeChild 96 n09691 (noneLeft _)) (by decide +kernel)
theorem n09692 : Solved ⟨6,0x60444112310f,3,0x0⟩ :=
  fork (s:=⟨6,0x60444112310f,3,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n09685 : Solved ⟨5,0x444112310f,4,0x1000101000000000000000000⟩ :=
  fork (s:=⟨5,0x444112310f,4,0x1000101000000000000000000⟩) (includeChild 72 n09686 (includeChild 80 n09690 (includeChild 96 n09692 (noneLeft _)))) (by decide +kernel)
theorem n09693 : Solved ⟨5,0x484112310f,4,0x1000100000000000000000000⟩ :=
  smaller 0x43210 0x6542310 4 (by decide +kernel)
theorem n09695 : Solved ⟨6,0x60504112310f,3,0x0⟩ :=
  fork (s:=⟨6,0x60504112310f,3,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n09694 : Solved ⟨5,0x504112310f,4,0x1000000000000000000000000⟩ :=
  fork (s:=⟨5,0x504112310f,4,0x1000000000000000000000000⟩) (includeChild 96 n09695 (noneLeft _)) (by decide +kernel)
theorem n09696 : Solved ⟨5,0x604112310f,4,0x0⟩ :=
  fork (s:=⟨5,0x604112310f,4,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n09672 : Solved ⟨4,0x4112310f,5,0x1000101140000000000000000⟩ :=
  fork (s:=⟨4,0x4112310f,5,0x1000101140000000000000000⟩) (includeChild 66 n09673 (includeChild 68 n09685 (includeChild 72 n09693 (includeChild 80 n09694 (includeChild 96 n09696 (noneLeft _)))))) (by decide +kernel)
end Prism.Frontier
end

section
set_option genInjectivity false
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 16384
namespace Prism.Frontier
theorem n09701 : Solved ⟨8,0x605048444212310f,1,0x0⟩ :=
  overfull 6 (by decide +kernel)
theorem n09700 : Solved ⟨7,0x5048444212310f,2,0x1000000000000000000000000⟩ :=
  fork (s:=⟨7,0x5048444212310f,2,0x1000000000000000000000000⟩) (includeChild 96 n09701 (noneLeft _)) (by decide +kernel)
theorem n09702 : Solved ⟨7,0x6048444212310f,2,0x0⟩ :=
  fork (s:=⟨7,0x6048444212310f,2,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n09699 : Solved ⟨6,0x48444212310f,3,0x1000100000000000000000000⟩ :=
  fork (s:=⟨6,0x48444212310f,3,0x1000100000000000000000000⟩) (includeChild 80 n09700 (includeChild 96 n09702 (noneLeft _))) (by decide +kernel)
theorem n09704 : Solved ⟨7,0x6050444212310f,2,0x0⟩ :=
  fork (s:=⟨7,0x6050444212310f,2,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n09703 : Solved ⟨6,0x50444212310f,3,0x1000000000000000000000000⟩ :=
  fork (s:=⟨6,0x50444212310f,3,0x1000000000000000000000000⟩) (includeChild 96 n09704 (noneLeft _)) (by decide +kernel)
theorem n09705 : Solved ⟨6,0x60444212310f,3,0x0⟩ :=
  fork (s:=⟨6,0x60444212310f,3,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n09698 : Solved ⟨5,0x444212310f,4,0x1000101000000000000000000⟩ :=
  fork (s:=⟨5,0x444212310f,4,0x1000101000000000000000000⟩) (includeChild 72 n09699 (includeChild 80 n09703 (includeChild 96 n09705 (noneLeft _)))) (by decide +kernel)
theorem n09706 : Solved ⟨5,0x484212310f,4,0x1000100000000000000000000⟩ :=
  smaller 0x43210 0x6542310 4 (by decide +kernel)
theorem n09708 : Solved ⟨6,0x60504212310f,3,0x0⟩ :=
  fork (s:=⟨6,0x60504212310f,3,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n09707 : Solved ⟨5,0x504212310f,4,0x1000000000000000000000000⟩ :=
  fork (s:=⟨5,0x504212310f,4,0x1000000000000000000000000⟩) (includeChild 96 n09708 (noneLeft _)) (by decide +kernel)
theorem n09709 : Solved ⟨5,0x604212310f,4,0x0⟩ :=
  fork (s:=⟨5,0x604212310f,4,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n09697 : Solved ⟨4,0x4212310f,5,0x1000101100000000000000000⟩ :=
  fork (s:=⟨4,0x4212310f,5,0x1000101100000000000000000⟩) (includeChild 68 n09698 (includeChild 72 n09706 (includeChild 80 n09707 (includeChild 96 n09709 (noneLeft _))))) (by decide +kernel)
theorem n09713 : Solved ⟨7,0x6050484412310f,2,0x0⟩ :=
  fork (s:=⟨7,0x6050484412310f,2,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n09712 : Solved ⟨6,0x50484412310f,3,0x1000000000000000000000000⟩ :=
  fork (s:=⟨6,0x50484412310f,3,0x1000000000000000000000000⟩) (includeChild 96 n09713 (noneLeft _)) (by decide +kernel)
theorem n09714 : Solved ⟨6,0x60484412310f,3,0x0⟩ :=
  fork (s:=⟨6,0x60484412310f,3,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n09711 : Solved ⟨5,0x484412310f,4,0x1000100000000000000000000⟩ :=
  fork (s:=⟨5,0x484412310f,4,0x1000100000000000000000000⟩) (includeChild 80 n09712 (includeChild 96 n09714 (noneLeft _))) (by decide +kernel)
theorem n09716 : Solved ⟨6,0x60504412310f,3,0x0⟩ :=
  fork (s:=⟨6,0x60504412310f,3,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n09715 : Solved ⟨5,0x504412310f,4,0x1000000000000000000000000⟩ :=
  fork (s:=⟨5,0x504412310f,4,0x1000000000000000000000000⟩) (includeChild 96 n09716 (noneLeft _)) (by decide +kernel)
theorem n09717 : Solved ⟨5,0x604412310f,4,0x0⟩ :=
  fork (s:=⟨5,0x604412310f,4,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n09710 : Solved ⟨4,0x4412310f,5,0x1000101000000000000000000⟩ :=
  fork (s:=⟨4,0x4412310f,5,0x1000101000000000000000000⟩) (includeChild 72 n09711 (includeChild 80 n09715 (includeChild 96 n09717 (noneLeft _)))) (by decide +kernel)
theorem n09718 : Solved ⟨4,0x4812310f,5,0x1000100000000000000000000⟩ :=
  smaller 0x3210 0x6542310 3 (by decide +kernel)
theorem n09720 : Solved ⟨5,0x605012310f,4,0x0⟩ :=
  fork (s:=⟨5,0x605012310f,4,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n09719 : Solved ⟨4,0x5012310f,5,0x1000000000000000000000000⟩ :=
  fork (s:=⟨4,0x5012310f,5,0x1000000000000000000000000⟩) (includeChild 96 n09720 (noneLeft _)) (by decide +kernel)
theorem n09721 : Solved ⟨4,0x6012310f,5,0x0⟩ :=
  fork (s:=⟨4,0x6012310f,5,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n09722 : Solved ⟨3,0x14310f,6,0x1000101160000011401000000⟩ :=
  smaller 0x210 0x6543120 2 (by decide +kernel)
theorem n09723 : Solved ⟨3,0x18310f,6,0x1000101160000011400000000⟩ :=
  smaller 0x210 0x6542310 2 (by decide +kernel)
theorem n09724 : Solved ⟨3,0x22310f,6,0x1000101160000011000000000⟩ :=
  smaller 0x210 0x6453210 2 (by decide +kernel)
theorem n09725 : Solved ⟨3,0x24310f,6,0x1000101160000010000000000⟩ :=
  smaller 0x210 0x6453210 2 (by decide +kernel)
theorem n09726 : Solved ⟨3,0x28310f,6,0x1000101160000000000000000⟩ :=
  smaller 0x210 0x6453210 2 (by decide +kernel)
theorem n09731 : Solved ⟨7,0x5048444241310f,2,0x1000000000000000000000000⟩ :=
  overfull 6 (by decide +kernel)
theorem n09732 : Solved ⟨7,0x6048444241310f,2,0x0⟩ :=
  overfull 6 (by decide +kernel)
theorem n09730 : Solved ⟨6,0x48444241310f,3,0x1000100000000000000000000⟩ :=
  fork (s:=⟨6,0x48444241310f,3,0x1000100000000000000000000⟩) (includeChild 80 n09731 (includeChild 96 n09732 (noneLeft _))) (by decide +kernel)
theorem n09734 : Solved ⟨7,0x6050444241310f,2,0x0⟩ :=
  overfull 6 (by decide +kernel)
theorem n09733 : Solved ⟨6,0x50444241310f,3,0x1000000000000000000000000⟩ :=
  fork (s:=⟨6,0x50444241310f,3,0x1000000000000000000000000⟩) (includeChild 96 n09734 (noneLeft _)) (by decide +kernel)
theorem n09735 : Solved ⟨6,0x60444241310f,3,0x0⟩ :=
  smaller 0x543210 0x6453210 5 (by decide +kernel)
theorem n09729 : Solved ⟨5,0x444241310f,4,0x1000101000000000000000000⟩ :=
  fork (s:=⟨5,0x444241310f,4,0x1000101000000000000000000⟩) (includeChild 72 n09730 (includeChild 80 n09733 (includeChild 96 n09735 (noneLeft _)))) (by decide +kernel)
theorem n09736 : Solved ⟨5,0x484241310f,4,0x1000100000000000000000000⟩ :=
  smaller 0x43210 0x6542310 4 (by decide +kernel)
theorem n09738 : Solved ⟨6,0x60504241310f,3,0x0⟩ :=
  fork (s:=⟨6,0x60504241310f,3,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n09737 : Solved ⟨5,0x504241310f,4,0x1000000000000000000000000⟩ :=
  fork (s:=⟨5,0x504241310f,4,0x1000000000000000000000000⟩) (includeChild 96 n09738 (noneLeft _)) (by decide +kernel)
theorem n09739 : Solved ⟨5,0x604241310f,4,0x0⟩ :=
  smaller 0x43210 0x6453210 4 (by decide +kernel)
theorem n09728 : Solved ⟨4,0x4241310f,5,0x1000101100000000000000000⟩ :=
  fork (s:=⟨4,0x4241310f,5,0x1000101100000000000000000⟩) (includeChild 68 n09729 (includeChild 72 n09736 (includeChild 80 n09737 (includeChild 96 n09739 (noneLeft _))))) (by decide +kernel)
theorem n09740 : Solved ⟨4,0x4441310f,5,0x1000101000000000000000000⟩ :=
  smaller 0x3210 0x6543120 3 (by decide +kernel)
theorem n09741 : Solved ⟨4,0x4841310f,5,0x1000100000000000000000000⟩ :=
  smaller 0x3210 0x6542310 3 (by decide +kernel)
theorem n09743 : Solved ⟨5,0x605041310f,4,0x0⟩ :=
  fork (s:=⟨5,0x605041310f,4,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n09742 : Solved ⟨4,0x5041310f,5,0x1000000000000000000000000⟩ :=
  fork (s:=⟨4,0x5041310f,5,0x1000000000000000000000000⟩) (includeChild 96 n09743 (noneLeft _)) (by decide +kernel)
theorem n09744 : Solved ⟨4,0x6041310f,5,0x0⟩ :=
  smaller 0x3210 0x6453210 3 (by decide +kernel)
theorem n09727 : Solved ⟨3,0x41310f,6,0x1000101140000000000000000⟩ :=
  fork (s:=⟨3,0x41310f,6,0x1000101140000000000000000⟩) (includeChild 66 n09728 (includeChild 68 n09740 (includeChild 72 n09741 (includeChild 80 n09742 (includeChild 96 n09744 (noneLeft _)))))) (by decide +kernel)
theorem n09749 : Solved ⟨7,0x6050484442310f,2,0x0⟩ :=
  overfull 6 (by decide +kernel)
theorem n09748 : Solved ⟨6,0x50484442310f,3,0x1000000000000000000000000⟩ :=
  fork (s:=⟨6,0x50484442310f,3,0x1000000000000000000000000⟩) (includeChild 96 n09749 (noneLeft _)) (by decide +kernel)
theorem n09750 : Solved ⟨6,0x60484442310f,3,0x0⟩ :=
  smaller 0x543210 0x6453210 5 (by decide +kernel)
theorem n09747 : Solved ⟨5,0x484442310f,4,0x1000100000000000000000000⟩ :=
  fork (s:=⟨5,0x484442310f,4,0x1000100000000000000000000⟩) (includeChild 80 n09748 (includeChild 96 n09750 (noneLeft _))) (by decide +kernel)
theorem n09752 : Solved ⟨6,0x60504442310f,3,0x0⟩ :=
  fork (s:=⟨6,0x60504442310f,3,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n09751 : Solved ⟨5,0x504442310f,4,0x1000000000000000000000000⟩ :=
  fork (s:=⟨5,0x504442310f,4,0x1000000000000000000000000⟩) (includeChild 96 n09752 (noneLeft _)) (by decide +kernel)
theorem n09753 : Solved ⟨5,0x604442310f,4,0x0⟩ :=
  smaller 0x43210 0x6453210 4 (by decide +kernel)
theorem n09746 : Solved ⟨4,0x4442310f,5,0x1000101000000000000000000⟩ :=
  fork (s:=⟨4,0x4442310f,5,0x1000101000000000000000000⟩) (includeChild 72 n09747 (includeChild 80 n09751 (includeChild 96 n09753 (noneLeft _)))) (by decide +kernel)
theorem n09754 : Solved ⟨4,0x4842310f,5,0x1000100000000000000000000⟩ :=
  smaller 0x3210 0x6542310 3 (by decide +kernel)
theorem n09756 : Solved ⟨5,0x605042310f,4,0x0⟩ :=
  fork (s:=⟨5,0x605042310f,4,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n09755 : Solved ⟨4,0x5042310f,5,0x1000000000000000000000000⟩ :=
  fork (s:=⟨4,0x5042310f,5,0x1000000000000000000000000⟩) (includeChild 96 n09756 (noneLeft _)) (by decide +kernel)
theorem n09757 : Solved ⟨4,0x6042310f,5,0x0⟩ :=
  smaller 0x3210 0x6453210 3 (by decide +kernel)
theorem n09745 : Solved ⟨3,0x42310f,6,0x1000101100000000000000000⟩ :=
  fork (s:=⟨3,0x42310f,6,0x1000101100000000000000000⟩) (includeChild 68 n09746 (includeChild 72 n09754 (includeChild 80 n09755 (includeChild 96 n09757 (noneLeft _))))) (by decide +kernel)
theorem n09758 : Solved ⟨3,0x44310f,6,0x1000101000000000000000000⟩ :=
  smaller 0x210 0x6543120 2 (by decide +kernel)
theorem n09759 : Solved ⟨3,0x48310f,6,0x1000100000000000000000000⟩ :=
  smaller 0x210 0x6542310 2 (by decide +kernel)
theorem n09761 : Solved ⟨4,0x6050310f,5,0x0⟩ :=
  fork (s:=⟨4,0x6050310f,5,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n09760 : Solved ⟨3,0x50310f,6,0x1000000000000000000000000⟩ :=
  fork (s:=⟨3,0x50310f,6,0x1000000000000000000000000⟩) (includeChild 96 n09761 (noneLeft _)) (by decide +kernel)
theorem n09767 : Solved ⟨8,0x282422181452310f,0,0x1000001120000000000000000⟩ :=
  identify 427 0xfed98cba74635210 0x6032154 (by decide +kernel)
theorem n09768 : Solved ⟨8,0x412422181452310f,0,0x1000001100000000000000000⟩ :=
  identify 374 0xfecbda8974653210 0x6352014 (by decide +kernel)
theorem n09769 : Solved ⟨8,0x442422181452310f,0,0x1000001000000000000000000⟩ :=
  identify 494 0xfecb98da74563210 0x6305124 (by decide +kernel)
theorem n09770 : Solved ⟨8,0x482422181452310f,0,0x1000000000000000000000000⟩ :=
  identify 401 0xfe98dbca76534210 0x6052314 (by decide +kernel)
theorem n09771 : Solved ⟨8,0x602422181452310f,0,0x0⟩ :=
  identify 504 0xfedc98ba74635210 0x6302154 (by decide +kernel)
theorem n09766 : Solved ⟨7,0x2422181452310f,1,0x1000001120000010000000000⟩ :=
  fork (s:=⟨7,0x2422181452310f,1,0x1000001120000010000000000⟩) (includeChild 40 n09767 (includeChild 65 n09768 (includeChild 68 n09769 (includeChild 72 n09770 (includeChild 96 n09771 (noneLeft _)))))) (by decide +kernel)
theorem n09772 : Solved ⟨7,0x2822181452310f,1,0x1000001120000000000000000⟩ :=
  smaller 0x6534210 0x6542310 6 (by decide +kernel)
theorem n09774 : Solved ⟨8,0x444122181452310f,0,0x1000001000000000000000000⟩ :=
  smaller 0x57643120 0x5643201 6 (by decide +kernel)
theorem n09775 : Solved ⟨8,0x484122181452310f,0,0x1000000000000000000000000⟩ :=
  smaller 0x76534210 0x6542310 7 (by decide +kernel)
theorem n09776 : Solved ⟨8,0x604122181452310f,0,0x0⟩ :=
  identify 1091 0xdcbaef9843756120 0x3256104 (by decide +kernel)
theorem n09773 : Solved ⟨7,0x4122181452310f,1,0x1000001100000000000000000⟩ :=
  fork (s:=⟨7,0x4122181452310f,1,0x1000001100000000000000000⟩) (includeChild 68 n09774 (includeChild 72 n09775 (includeChild 96 n09776 (noneLeft _)))) (by decide +kernel)
theorem n09778 : Solved ⟨8,0x484422181452310f,0,0x1000000000000000000000000⟩ :=
  identify 1010 0xed98fcba57643120 0x5063214 (by decide +kernel)
theorem n09779 : Solved ⟨8,0x604422181452310f,0,0x0⟩ :=
  identify 1093 0xdc98feba47653120 0x3065214 (by decide +kernel)
theorem n09777 : Solved ⟨7,0x4422181452310f,1,0x1000001000000000000000000⟩ :=
  fork (s:=⟨7,0x4422181452310f,1,0x1000001000000000000000000⟩) (includeChild 72 n09778 (includeChild 96 n09779 (noneLeft _))) (by decide +kernel)
theorem n09780 : Solved ⟨7,0x4822181452310f,1,0x1000000000000000000000000⟩ :=
  smaller 0x6534210 0x6542310 6 (by decide +kernel)
theorem n09781 : Solved ⟨7,0x6022181452310f,1,0x0⟩ :=
  fork (s:=⟨7,0x6022181452310f,1,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n09765 : Solved ⟨6,0x22181452310f,2,0x1000001120000011000000000⟩ :=
  fork (s:=⟨6,0x22181452310f,2,0x1000001120000011000000000⟩) (includeChild 36 n09766 (includeChild 40 n09772 (includeChild 65 n09773 (includeChild 68 n09777 (includeChild 72 n09780 (includeChild 96 n09781 (noneLeft _))))))) (by decide +kernel)
theorem n09784 : Solved ⟨8,0x412824181452310f,0,0x1000001100000000000000000⟩ :=
  smaller 0x65743120 0x5643201 5 (by decide +kernel)
theorem n09785 : Solved ⟨8,0x442824181452310f,0,0x1000001000000000000000000⟩ :=
  identify 900 0xfe98badc76543210 0x6015324 (by decide +kernel)
theorem n09786 : Solved ⟨8,0x482824181452310f,0,0x1000000000000000000000000⟩ :=
  smaller 0x75634210 0x6542310 7 (by decide +kernel)
theorem n09787 : Solved ⟨8,0x602824181452310f,0,0x0⟩ :=
  identify 902 0xfe98badc76453210 0x6013254 (by decide +kernel)
theorem n09783 : Solved ⟨7,0x2824181452310f,1,0x1000001120000000000000000⟩ :=
  fork (s:=⟨7,0x2824181452310f,1,0x1000001120000000000000000⟩) (includeChild 65 n09784 (includeChild 68 n09785 (includeChild 72 n09786 (includeChild 96 n09787 (noneLeft _))))) (by decide +kernel)
theorem n09788 : Solved ⟨7,0x4124181452310f,1,0x1000001100000000000000000⟩ :=
  smaller 0x5643120 0x5643201 5 (by decide +kernel)
theorem n09790 : Solved ⟨8,0x484424181452310f,0,0x1000000000000000000000000⟩ :=
  smaller 0x57643120 0x5643201 6 (by decide +kernel)
theorem n09791 : Solved ⟨8,0x604424181452310f,0,0x0⟩ :=
  identify 1128 0xdcba98ef47563210 0x3105642 (by decide +kernel)
theorem n09789 : Solved ⟨7,0x4424181452310f,1,0x1000001000000000000000000⟩ :=
  fork (s:=⟨7,0x4424181452310f,1,0x1000001000000000000000000⟩) (includeChild 72 n09790 (includeChild 96 n09791 (noneLeft _))) (by decide +kernel)
theorem n09793 : Solved ⟨8,0x604824181452310f,0,0x0⟩ :=
  identify 1098 0xba98efdc75643210 0x1056324 (by decide +kernel)
theorem n09792 : Solved ⟨7,0x4824181452310f,1,0x1000000000000000000000000⟩ :=
  fork (s:=⟨7,0x4824181452310f,1,0x1000000000000000000000000⟩) (includeChild 96 n09793 (noneLeft _)) (by decide +kernel)
theorem n09794 : Solved ⟨7,0x6024181452310f,1,0x0⟩ :=
  fork (s:=⟨7,0x6024181452310f,1,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n09782 : Solved ⟨6,0x24181452310f,2,0x1000001120000010000000000⟩ :=
  fork (s:=⟨6,0x24181452310f,2,0x1000001120000010000000000⟩) (includeChild 40 n09783 (includeChild 65 n09788 (includeChild 68 n09789 (includeChild 72 n09792 (includeChild 96 n09794 (noneLeft _)))))) (by decide +kernel)
theorem n09795 : Solved ⟨6,0x28181452310f,2,0x1000001120000000000000000⟩ :=
  smaller 0x534210 0x6542310 5 (by decide +kernel)
theorem n09796 : Solved ⟨6,0x41181452310f,2,0x1000001100000000000000000⟩ :=
  smaller 0x543120 0x5643201 5 (by decide +kernel)
theorem n09797 : Solved ⟨6,0x44181452310f,2,0x1000001000000000000000000⟩ :=
  smaller 0x543120 0x5643201 5 (by decide +kernel)
theorem n09798 : Solved ⟨6,0x48181452310f,2,0x1000000000000000000000000⟩ :=
  smaller 0x534210 0x6542310 5 (by decide +kernel)
theorem n09799 : Solved ⟨6,0x60181452310f,2,0x0⟩ :=
  fork (s:=⟨6,0x60181452310f,2,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n09764 : Solved ⟨5,0x181452310f,3,0x1000001120000011400000000⟩ :=
  fork (s:=⟨5,0x181452310f,3,0x1000001120000011400000000⟩) (includeChild 34 n09765 (includeChild 36 n09782 (includeChild 40 n09795 (includeChild 65 n09796 (includeChild 68 n09797 (includeChild 72 n09798 (includeChild 96 n09799 (noneLeft _)))))))) (by decide +kernel)
theorem n09803 : Solved ⟨8,0x412824221452310f,0,0x1000001100000000000000000⟩ :=
  identify 677 0xfecba8d976354210 0x6320415 (by decide +kernel)
theorem n09804 : Solved ⟨8,0x442824221452310f,0,0x1000001000000000000000000⟩ :=
  identify 840 0xfecb98da76345210 0x6304152 (by decide +kernel)
theorem n09805 : Solved ⟨8,0x482824221452310f,0,0x1000000000000000000000000⟩ :=
  identify 679 0xfe98bcda73564210 0x6023415 (by decide +kernel)
theorem n09806 : Solved ⟨8,0x602824221452310f,0,0x0⟩ :=
  overfull 5 (by decide +kernel)
theorem n09802 : Solved ⟨7,0x2824221452310f,1,0x1000001120000000000000000⟩ :=
  fork (s:=⟨7,0x2824221452310f,1,0x1000001120000000000000000⟩) (includeChild 65 n09803 (includeChild 68 n09804 (includeChild 72 n09805 (includeChild 96 n09806 (noneLeft _))))) (by decide +kernel)
theorem n09808 : Solved ⟨8,0x444124221452310f,0,0x1000001000000000000000000⟩ :=
  identify 533 0xcbaefd9845673120 0x3564102 (by decide +kernel)
theorem n09809 : Solved ⟨8,0x484124221452310f,0,0x1000000000000000000000000⟩ :=
  identify 685 0xcbedfa9875436120 0x3546210 (by decide +kernel)
theorem n09810 : Solved ⟨8,0x604124221452310f,0,0x0⟩ :=
  identify 850 0xdcbfea8967354210 0x3642015 (by decide +kernel)
theorem n09807 : Solved ⟨7,0x4124221452310f,1,0x1000001100000000000000000⟩ :=
  fork (s:=⟨7,0x4124221452310f,1,0x1000001100000000000000000⟩) (includeChild 68 n09808 (includeChild 72 n09809 (includeChild 96 n09810 (noneLeft _)))) (by decide +kernel)
theorem n09812 : Solved ⟨8,0x484424221452310f,0,0x1000000000000000000000000⟩ :=
  identify 1056 0xcb98edfa74536120 0x3054612 (by decide +kernel)
theorem n09813 : Solved ⟨8,0x604424221452310f,0,0x0⟩ :=
  identify 1080 0xdcb98fea76345120 0x3064152 (by decide +kernel)
theorem n09811 : Solved ⟨7,0x4424221452310f,1,0x1000001000000000000000000⟩ :=
  fork (s:=⟨7,0x4424221452310f,1,0x1000001000000000000000000⟩) (includeChild 72 n09812 (includeChild 96 n09813 (noneLeft _))) (by decide +kernel)
theorem n09815 : Solved ⟨8,0x604824221452310f,0,0x0⟩ :=
  identify 1097 0xdc98efba63754120 0x3046215 (by decide +kernel)
theorem n09814 : Solved ⟨7,0x4824221452310f,1,0x1000000000000000000000000⟩ :=
  fork (s:=⟨7,0x4824221452310f,1,0x1000000000000000000000000⟩) (includeChild 96 n09815 (noneLeft _)) (by decide +kernel)
theorem n09816 : Solved ⟨7,0x6024221452310f,1,0x0⟩ :=
  fork (s:=⟨7,0x6024221452310f,1,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n09801 : Solved ⟨6,0x24221452310f,2,0x1000001120000010000000000⟩ :=
  fork (s:=⟨6,0x24221452310f,2,0x1000001120000010000000000⟩) (includeChild 40 n09802 (includeChild 65 n09807 (includeChild 68 n09811 (includeChild 72 n09814 (includeChild 96 n09816 (noneLeft _)))))) (by decide +kernel)
theorem n09819 : Solved ⟨8,0x444128221452310f,0,0x1000001000000000000000000⟩ :=
  smaller 0x54763120 0x5643201 5 (by decide +kernel)
theorem n09820 : Solved ⟨8,0x484128221452310f,0,0x1000000000000000000000000⟩ :=
  identify 684 0xbaefdc9835476120 0x2564310 (by decide +kernel)
theorem n09821 : Solved ⟨8,0x604128221452310f,0,0x0⟩ :=
  identify 1092 0xdcbafe8953674210 0x3264015 (by decide +kernel)
theorem n09818 : Solved ⟨7,0x4128221452310f,1,0x1000001100000000000000000⟩ :=
  fork (s:=⟨7,0x4128221452310f,1,0x1000001100000000000000000⟩) (includeChild 68 n09819 (includeChild 72 n09820 (includeChild 96 n09821 (noneLeft _)))) (by decide +kernel)
theorem n09823 : Solved ⟨8,0x484428221452310f,0,0x1000000000000000000000000⟩ :=
  identify 916 0x98febcad67543120 0x652314 (by decide +kernel)
theorem n09824 : Solved ⟨8,0x604428221452310f,0,0x0⟩ :=
  identify 1094 0xdc98feba56734120 0x3064215 (by decide +kernel)
theorem n09822 : Solved ⟨7,0x4428221452310f,1,0x1000001000000000000000000⟩ :=
  fork (s:=⟨7,0x4428221452310f,1,0x1000001000000000000000000⟩) (includeChild 72 n09823 (includeChild 96 n09824 (noneLeft _))) (by decide +kernel)
theorem n09826 : Solved ⟨8,0x604828221452310f,0,0x0⟩ :=
  identify 1096 0xcb98feda36754120 0x2064315 (by decide +kernel)
theorem n09825 : Solved ⟨7,0x4828221452310f,1,0x1000000000000000000000000⟩ :=
  fork (s:=⟨7,0x4828221452310f,1,0x1000000000000000000000000⟩) (includeChild 96 n09826 (noneLeft _)) (by decide +kernel)
theorem n09827 : Solved ⟨7,0x6028221452310f,1,0x0⟩ :=
  fork (s:=⟨7,0x6028221452310f,1,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n09817 : Solved ⟨6,0x28221452310f,2,0x1000001120000000000000000⟩ :=
  fork (s:=⟨6,0x28221452310f,2,0x1000001120000000000000000⟩) (includeChild 65 n09818 (includeChild 68 n09822 (includeChild 72 n09825 (includeChild 96 n09827 (noneLeft _))))) (by decide +kernel)
theorem n09829 : Solved ⟨7,0x4441221452310f,1,0x1000001000000000000000000⟩ :=
  smaller 0x4653120 0x5643201 5 (by decide +kernel)
theorem n09830 : Solved ⟨7,0x4841221452310f,1,0x1000000000000000000000000⟩ :=
  smaller 0x4653120 0x5643201 5 (by decide +kernel)
theorem n09831 : Solved ⟨7,0x6041221452310f,1,0x0⟩ :=
  fork (s:=⟨7,0x6041221452310f,1,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n09828 : Solved ⟨6,0x41221452310f,2,0x1000001100000000000000000⟩ :=
  fork (s:=⟨6,0x41221452310f,2,0x1000001100000000000000000⟩) (includeChild 68 n09829 (includeChild 72 n09830 (includeChild 96 n09831 (noneLeft _)))) (by decide +kernel)
theorem n09834 : Solved ⟨8,0x604844221452310f,0,0x0⟩ :=
  identify 1095 0xdc98feba64735120 0x3054216 (by decide +kernel)
theorem n09833 : Solved ⟨7,0x4844221452310f,1,0x1000000000000000000000000⟩ :=
  fork (s:=⟨7,0x4844221452310f,1,0x1000000000000000000000000⟩) (includeChild 96 n09834 (noneLeft _)) (by decide +kernel)
theorem n09835 : Solved ⟨7,0x6044221452310f,1,0x0⟩ :=
  fork (s:=⟨7,0x6044221452310f,1,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n09832 : Solved ⟨6,0x44221452310f,2,0x1000001000000000000000000⟩ :=
  fork (s:=⟨6,0x44221452310f,2,0x1000001000000000000000000⟩) (includeChild 72 n09833 (includeChild 96 n09835 (noneLeft _))) (by decide +kernel)
theorem n09837 : Solved ⟨7,0x6048221452310f,1,0x0⟩ :=
  fork (s:=⟨7,0x6048221452310f,1,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n09836 : Solved ⟨6,0x48221452310f,2,0x1000000000000000000000000⟩ :=
  fork (s:=⟨6,0x48221452310f,2,0x1000000000000000000000000⟩) (includeChild 96 n09837 (noneLeft _)) (by decide +kernel)
theorem n09838 : Solved ⟨6,0x60221452310f,2,0x0⟩ :=
  fork (s:=⟨6,0x60221452310f,2,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n09800 : Solved ⟨5,0x221452310f,3,0x1000001120000011000000000⟩ :=
  fork (s:=⟨5,0x221452310f,3,0x1000001120000011000000000⟩) (includeChild 36 n09801 (includeChild 40 n09817 (includeChild 65 n09828 (includeChild 68 n09832 (includeChild 72 n09836 (includeChild 96 n09838 (noneLeft _))))))) (by decide +kernel)
theorem n09841 : Solved ⟨7,0x4128241452310f,1,0x1000001100000000000000000⟩ :=
  smaller 0x5463120 0x5643201 4 (by decide +kernel)
theorem n09843 : Solved ⟨8,0x484428241452310f,0,0x1000000000000000000000000⟩ :=
  identify 1059 0xba98efdc54763210 0x1056432 (by decide +kernel)
theorem n09844 : Solved ⟨8,0x604428241452310f,0,0x0⟩ :=
  identify 1129 0xdc98bafe57634120 0x3016452 (by decide +kernel)
theorem n09842 : Solved ⟨7,0x4428241452310f,1,0x1000001000000000000000000⟩ :=
  fork (s:=⟨7,0x4428241452310f,1,0x1000001000000000000000000⟩) (includeChild 72 n09843 (includeChild 96 n09844 (noneLeft _))) (by decide +kernel)
theorem n09846 : Solved ⟨8,0x604828241452310f,0,0x0⟩ :=
  identify 1099 0x98bafecd67345120 0x164235 (by decide +kernel)
theorem n09845 : Solved ⟨7,0x4828241452310f,1,0x1000000000000000000000000⟩ :=
  fork (s:=⟨7,0x4828241452310f,1,0x1000000000000000000000000⟩) (includeChild 96 n09846 (noneLeft _)) (by decide +kernel)
theorem n09847 : Solved ⟨7,0x6028241452310f,1,0x0⟩ :=
  fork (s:=⟨7,0x6028241452310f,1,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n09840 : Solved ⟨6,0x28241452310f,2,0x1000001120000000000000000⟩ :=
  fork (s:=⟨6,0x28241452310f,2,0x1000001120000000000000000⟩) (includeChild 65 n09841 (includeChild 68 n09842 (includeChild 72 n09845 (includeChild 96 n09847 (noneLeft _))))) (by decide +kernel)
theorem n09848 : Solved ⟨6,0x41241452310f,2,0x1000001100000000000000000⟩ :=
  smaller 0x453120 0x5643201 4 (by decide +kernel)
theorem n09850 : Solved ⟨7,0x4844241452310f,1,0x1000000000000000000000000⟩ :=
  smaller 0x4653120 0x5643201 5 (by decide +kernel)
theorem n09851 : Solved ⟨7,0x6044241452310f,1,0x0⟩ :=
  fork (s:=⟨7,0x6044241452310f,1,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n09849 : Solved ⟨6,0x44241452310f,2,0x1000001000000000000000000⟩ :=
  fork (s:=⟨6,0x44241452310f,2,0x1000001000000000000000000⟩) (includeChild 72 n09850 (includeChild 96 n09851 (noneLeft _))) (by decide +kernel)
theorem n09853 : Solved ⟨7,0x6048241452310f,1,0x0⟩ :=
  fork (s:=⟨7,0x6048241452310f,1,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n09852 : Solved ⟨6,0x48241452310f,2,0x1000000000000000000000000⟩ :=
  fork (s:=⟨6,0x48241452310f,2,0x1000000000000000000000000⟩) (includeChild 96 n09853 (noneLeft _)) (by decide +kernel)
theorem n09854 : Solved ⟨6,0x60241452310f,2,0x0⟩ :=
  fork (s:=⟨6,0x60241452310f,2,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n09839 : Solved ⟨5,0x241452310f,3,0x1000001120000010000000000⟩ :=
  fork (s:=⟨5,0x241452310f,3,0x1000001120000010000000000⟩) (includeChild 40 n09840 (includeChild 65 n09848 (includeChild 68 n09849 (includeChild 72 n09852 (includeChild 96 n09854 (noneLeft _)))))) (by decide +kernel)
theorem n09856 : Solved ⟨6,0x41281452310f,2,0x1000001100000000000000000⟩ :=
  smaller 0x453120 0x5643201 4 (by decide +kernel)
theorem n09857 : Solved ⟨6,0x44281452310f,2,0x1000001000000000000000000⟩ :=
  smaller 0x453120 0x5643201 4 (by decide +kernel)
theorem n09859 : Solved ⟨7,0x6048281452310f,1,0x0⟩ :=
  fork (s:=⟨7,0x6048281452310f,1,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n09858 : Solved ⟨6,0x48281452310f,2,0x1000000000000000000000000⟩ :=
  fork (s:=⟨6,0x48281452310f,2,0x1000000000000000000000000⟩) (includeChild 96 n09859 (noneLeft _)) (by decide +kernel)
theorem n09860 : Solved ⟨6,0x60281452310f,2,0x0⟩ :=
  fork (s:=⟨6,0x60281452310f,2,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n09855 : Solved ⟨5,0x281452310f,3,0x1000001120000000000000000⟩ :=
  fork (s:=⟨5,0x281452310f,3,0x1000001120000000000000000⟩) (includeChild 65 n09856 (includeChild 68 n09857 (includeChild 72 n09858 (includeChild 96 n09860 (noneLeft _))))) (by decide +kernel)
theorem n09861 : Solved ⟨5,0x411452310f,3,0x1000001100000000000000000⟩ :=
  smaller 0x43120 0x5643201 4 (by decide +kernel)
theorem n09862 : Solved ⟨5,0x441452310f,3,0x1000001000000000000000000⟩ :=
  smaller 0x43120 0x5643201 4 (by decide +kernel)
theorem n09863 : Solved ⟨5,0x481452310f,3,0x1000000000000000000000000⟩ :=
  smaller 0x43120 0x5643201 4 (by decide +kernel)
theorem n09864 : Solved ⟨5,0x601452310f,3,0x0⟩ :=
  fork (s:=⟨5,0x601452310f,3,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n09763 : Solved ⟨4,0x1452310f,4,0x1000001120000011401000000⟩ :=
  fork (s:=⟨4,0x1452310f,4,0x1000001120000011401000000⟩) (includeChild 24 n09764 (includeChild 34 n09800 (includeChild 36 n09839 (includeChild 40 n09855 (includeChild 65 n09861 (includeChild 68 n09862 (includeChild 72 n09863 (includeChild 96 n09864 (noneLeft _))))))))) (by decide +kernel)
theorem n09865 : Solved ⟨4,0x1852310f,4,0x1000001120000011400000000⟩ :=
  smaller 0x3210 0x6542310 3 (by decide +kernel)
theorem n09870 : Solved ⟨8,0x444128242252310f,0,0x1000001000000000000000000⟩ :=
  identify 802 0xedcba8f957463120 0x4320615 (by decide +kernel)
theorem n09871 : Solved ⟨8,0x484128242252310f,0,0x1000000000000000000000000⟩ :=
  smaller 0x76453210 0x6542310 7 (by decide +kernel)
theorem n09872 : Solved ⟨8,0x604128242252310f,0,0x0⟩ :=
  overfull 5 (by decide +kernel)
theorem n09869 : Solved ⟨7,0x4128242252310f,1,0x1000001100000000000000000⟩ :=
  fork (s:=⟨7,0x4128242252310f,1,0x1000001100000000000000000⟩) (includeChild 68 n09870 (includeChild 72 n09871 (includeChild 96 n09872 (noneLeft _)))) (by decide +kernel)
theorem n09874 : Solved ⟨8,0x484428242252310f,0,0x1000000000000000000000000⟩ :=
  identify 1033 0xed98cbfa75643120 0x4032615 (by decide +kernel)
theorem n09875 : Solved ⟨8,0x604428242252310f,0,0x0⟩ :=
  overfull 5 (by decide +kernel)
theorem n09873 : Solved ⟨7,0x4428242252310f,1,0x1000001000000000000000000⟩ :=
  fork (s:=⟨7,0x4428242252310f,1,0x1000001000000000000000000⟩) (includeChild 72 n09874 (includeChild 96 n09875 (noneLeft _))) (by decide +kernel)
theorem n09876 : Solved ⟨7,0x4828242252310f,1,0x1000000000000000000000000⟩ :=
  smaller 0x6453210 0x6542310 6 (by decide +kernel)
theorem n09877 : Solved ⟨7,0x6028242252310f,1,0x0⟩ :=
  overfull 5 (by decide +kernel)
theorem n09868 : Solved ⟨6,0x28242252310f,2,0x1000001120000000000000000⟩ :=
  fork (s:=⟨6,0x28242252310f,2,0x1000001120000000000000000⟩) (includeChild 65 n09869 (includeChild 68 n09873 (includeChild 72 n09876 (includeChild 96 n09877 (noneLeft _))))) (by decide +kernel)
theorem n09880 : Solved ⟨8,0x484441242252310f,0,0x1000000000000000000000000⟩ :=
  smaller 0x43765120 0x5643201 5 (by decide +kernel)
theorem n09881 : Solved ⟨8,0x604441242252310f,0,0x0⟩ :=
  identify 941 0xdcbfea9846357210 0x3421056 (by decide +kernel)
theorem n09879 : Solved ⟨7,0x4441242252310f,1,0x1000001000000000000000000⟩ :=
  fork (s:=⟨7,0x4441242252310f,1,0x1000001000000000000000000⟩) (includeChild 72 n09880 (includeChild 96 n09881 (noneLeft _))) (by decide +kernel)
theorem n09883 : Solved ⟨8,0x604841242252310f,0,0x0⟩ :=
  identify 804 0xfedcba9864357210 0x4321056 (by decide +kernel)
theorem n09882 : Solved ⟨7,0x4841242252310f,1,0x1000000000000000000000000⟩ :=
  fork (s:=⟨7,0x4841242252310f,1,0x1000000000000000000000000⟩) (includeChild 96 n09883 (noneLeft _)) (by decide +kernel)
theorem n09884 : Solved ⟨7,0x6041242252310f,1,0x0⟩ :=
  fork (s:=⟨7,0x6041242252310f,1,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n09878 : Solved ⟨6,0x41242252310f,2,0x1000001100000000000000000⟩ :=
  fork (s:=⟨6,0x41242252310f,2,0x1000001100000000000000000⟩) (includeChild 68 n09879 (includeChild 72 n09882 (includeChild 96 n09884 (noneLeft _)))) (by decide +kernel)
theorem n09887 : Solved ⟨8,0x604844242252310f,0,0x0⟩ :=
  identify 907 0xfedc98ba65437120 0x4302165 (by decide +kernel)
theorem n09886 : Solved ⟨7,0x4844242252310f,1,0x1000000000000000000000000⟩ :=
  fork (s:=⟨7,0x4844242252310f,1,0x1000000000000000000000000⟩) (includeChild 96 n09887 (noneLeft _)) (by decide +kernel)
theorem n09888 : Solved ⟨7,0x6044242252310f,1,0x0⟩ :=
  fork (s:=⟨7,0x6044242252310f,1,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n09885 : Solved ⟨6,0x44242252310f,2,0x1000001000000000000000000⟩ :=
  fork (s:=⟨6,0x44242252310f,2,0x1000001000000000000000000⟩) (includeChild 72 n09886 (includeChild 96 n09888 (noneLeft _))) (by decide +kernel)
theorem n09890 : Solved ⟨7,0x6048242252310f,1,0x0⟩ :=
  fork (s:=⟨7,0x6048242252310f,1,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n09889 : Solved ⟨6,0x48242252310f,2,0x1000000000000000000000000⟩ :=
  fork (s:=⟨6,0x48242252310f,2,0x1000000000000000000000000⟩) (includeChild 96 n09890 (noneLeft _)) (by decide +kernel)
theorem n09891 : Solved ⟨6,0x60242252310f,2,0x0⟩ :=
  fork (s:=⟨6,0x60242252310f,2,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n09867 : Solved ⟨5,0x242252310f,3,0x1000001120000010000000000⟩ :=
  fork (s:=⟨5,0x242252310f,3,0x1000001120000010000000000⟩) (includeChild 40 n09868 (includeChild 65 n09878 (includeChild 68 n09885 (includeChild 72 n09889 (includeChild 96 n09891 (noneLeft _)))))) (by decide +kernel)
theorem n09892 : Solved ⟨5,0x282252310f,3,0x1000001120000000000000000⟩ :=
  smaller 0x43210 0x6542310 4 (by decide +kernel)
theorem n09894 : Solved ⟨6,0x44412252310f,2,0x1000001000000000000000000⟩ :=
  smaller 0x354120 0x5643201 4 (by decide +kernel)
theorem n09895 : Solved ⟨6,0x48412252310f,2,0x1000000000000000000000000⟩ :=
  smaller 0x543210 0x6542310 5 (by decide +kernel)
theorem n09896 : Solved ⟨6,0x60412252310f,2,0x0⟩ :=
  fork (s:=⟨6,0x60412252310f,2,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n09893 : Solved ⟨5,0x412252310f,3,0x1000001100000000000000000⟩ :=
  fork (s:=⟨5,0x412252310f,3,0x1000001100000000000000000⟩) (includeChild 68 n09894 (includeChild 72 n09895 (includeChild 96 n09896 (noneLeft _)))) (by decide +kernel)
theorem n09899 : Solved ⟨7,0x6048442252310f,1,0x0⟩ :=
  fork (s:=⟨7,0x6048442252310f,1,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n09898 : Solved ⟨6,0x48442252310f,2,0x1000000000000000000000000⟩ :=
  fork (s:=⟨6,0x48442252310f,2,0x1000000000000000000000000⟩) (includeChild 96 n09899 (noneLeft _)) (by decide +kernel)
theorem n09900 : Solved ⟨6,0x60442252310f,2,0x0⟩ :=
  fork (s:=⟨6,0x60442252310f,2,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n09897 : Solved ⟨5,0x442252310f,3,0x1000001000000000000000000⟩ :=
  fork (s:=⟨5,0x442252310f,3,0x1000001000000000000000000⟩) (includeChild 72 n09898 (includeChild 96 n09900 (noneLeft _))) (by decide +kernel)
theorem n09901 : Solved ⟨5,0x482252310f,3,0x1000000000000000000000000⟩ :=
  smaller 0x43210 0x6542310 4 (by decide +kernel)
theorem n09902 : Solved ⟨5,0x602252310f,3,0x0⟩ :=
  fork (s:=⟨5,0x602252310f,3,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n09866 : Solved ⟨4,0x2252310f,4,0x1000001120000011000000000⟩ :=
  fork (s:=⟨4,0x2252310f,4,0x1000001120000011000000000⟩) (includeChild 36 n09867 (includeChild 40 n09892 (includeChild 65 n09893 (includeChild 68 n09897 (includeChild 72 n09901 (includeChild 96 n09902 (noneLeft _))))))) (by decide +kernel)
theorem n09905 : Solved ⟨6,0x41282452310f,2,0x1000001100000000000000000⟩ :=
  smaller 0x435120 0x5643201 3 (by decide +kernel)
theorem n09908 : Solved ⟨8,0x604844282452310f,0,0x0⟩ :=
  identify 1038 0xfeba98dc46357210 0x4103256 (by decide +kernel)
theorem n09907 : Solved ⟨7,0x4844282452310f,1,0x1000000000000000000000000⟩ :=
  fork (s:=⟨7,0x4844282452310f,1,0x1000000000000000000000000⟩) (includeChild 96 n09908 (noneLeft _)) (by decide +kernel)
theorem n09909 : Solved ⟨7,0x6044282452310f,1,0x0⟩ :=
  fork (s:=⟨7,0x6044282452310f,1,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n09906 : Solved ⟨6,0x44282452310f,2,0x1000001000000000000000000⟩ :=
  fork (s:=⟨6,0x44282452310f,2,0x1000001000000000000000000⟩) (includeChild 72 n09907 (includeChild 96 n09909 (noneLeft _))) (by decide +kernel)
theorem n09910 : Solved ⟨6,0x48282452310f,2,0x1000000000000000000000000⟩ :=
  smaller 0x534210 0x6542310 5 (by decide +kernel)
theorem n09911 : Solved ⟨6,0x60282452310f,2,0x0⟩ :=
  fork (s:=⟨6,0x60282452310f,2,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n09904 : Solved ⟨5,0x282452310f,3,0x1000001120000000000000000⟩ :=
  fork (s:=⟨5,0x282452310f,3,0x1000001120000000000000000⟩) (includeChild 65 n09905 (includeChild 68 n09906 (includeChild 72 n09910 (includeChild 96 n09911 (noneLeft _))))) (by decide +kernel)
theorem n09912 : Solved ⟨5,0x412452310f,3,0x1000001100000000000000000⟩ :=
  smaller 0x34120 0x5643201 3 (by decide +kernel)
theorem n09914 : Solved ⟨6,0x48442452310f,2,0x1000000000000000000000000⟩ :=
  smaller 0x354120 0x5643201 4 (by decide +kernel)
theorem n09915 : Solved ⟨6,0x60442452310f,2,0x0⟩ :=
  fork (s:=⟨6,0x60442452310f,2,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n09913 : Solved ⟨5,0x442452310f,3,0x1000001000000000000000000⟩ :=
  fork (s:=⟨5,0x442452310f,3,0x1000001000000000000000000⟩) (includeChild 72 n09914 (includeChild 96 n09915 (noneLeft _))) (by decide +kernel)
theorem n09917 : Solved ⟨6,0x60482452310f,2,0x0⟩ :=
  fork (s:=⟨6,0x60482452310f,2,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n09916 : Solved ⟨5,0x482452310f,3,0x1000000000000000000000000⟩ :=
  fork (s:=⟨5,0x482452310f,3,0x1000000000000000000000000⟩) (includeChild 96 n09917 (noneLeft _)) (by decide +kernel)
theorem n09918 : Solved ⟨5,0x602452310f,3,0x0⟩ :=
  fork (s:=⟨5,0x602452310f,3,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n09903 : Solved ⟨4,0x2452310f,4,0x1000001120000010000000000⟩ :=
  fork (s:=⟨4,0x2452310f,4,0x1000001120000010000000000⟩) (includeChild 40 n09904 (includeChild 65 n09912 (includeChild 68 n09913 (includeChild 72 n09916 (includeChild 96 n09918 (noneLeft _)))))) (by decide +kernel)
theorem n09919 : Solved ⟨4,0x2852310f,4,0x1000001120000000000000000⟩ :=
  smaller 0x3210 0x6542310 3 (by decide +kernel)
theorem n09920 : Solved ⟨4,0x4152310f,4,0x1000001100000000000000000⟩ :=
  smaller 0x3120 0x5643201 3 (by decide +kernel)
theorem n09921 : Solved ⟨4,0x4452310f,4,0x1000001000000000000000000⟩ :=
  smaller 0x3120 0x5643201 3 (by decide +kernel)
theorem n09922 : Solved ⟨4,0x4852310f,4,0x1000000000000000000000000⟩ :=
  smaller 0x3210 0x6542310 3 (by decide +kernel)
theorem n09923 : Solved ⟨4,0x6052310f,4,0x0⟩ :=
  fork (s:=⟨4,0x6052310f,4,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n09927 : Solved ⟨7,0x2218146452310f,0,0x1020000010000000000⟩ :=
  identify 803 0xfecb879da5642310 0x6301524 (by decide +kernel)
theorem n09928 : Solved ⟨7,0x2818146452310f,0,0x1020000000000000000⟩ :=
  identify 906 0xfe87a9cdb6542310 0x6013524 (by decide +kernel)
theorem n09929 : Solved ⟨7,0x4118146452310f,0,0x1000000000000000000⟩ :=
  smaller 0x6543120 0x5643201 6 (by decide +kernel)
theorem n09930 : Solved ⟨7,0x4818146452310f,0,0x0⟩ :=
  smaller 0x6543120 0x5643201 6 (by decide +kernel)
theorem n09926 : Solved ⟨6,0x18146452310f,1,0x1020000010400000000⟩ :=
  fork (s:=⟨6,0x18146452310f,1,0x1020000010400000000⟩) (includeChild 34 n09927 (includeChild 40 n09928 (includeChild 65 n09929 (includeChild 72 n09930 (noneLeft _))))) (by decide +kernel)
theorem n09932 : Solved ⟨7,0x2822146452310f,0,0x1020000000000000000⟩ :=
  smaller 0x4652310 0x6453120 5 (by decide +kernel)
theorem n09933 : Solved ⟨7,0x4122146452310f,0,0x1000000000000000000⟩ :=
  identify 534 0xcbadef9874561230 0x3456210 (by decide +kernel)
theorem n09934 : Solved ⟨7,0x4822146452310f,0,0x0⟩ :=
  identify 1057 0xcb87edf9a6541320 0x3054612 (by decide +kernel)
theorem n09931 : Solved ⟨6,0x22146452310f,1,0x1020000010000000000⟩ :=
  fork (s:=⟨6,0x22146452310f,1,0x1020000010000000000⟩) (includeChild 40 n09932 (includeChild 65 n09933 (includeChild 72 n09934 (noneLeft _)))) (by decide +kernel)
theorem n09936 : Solved ⟨7,0x4128146452310f,0,0x1000000000000000000⟩ :=
  smaller 0x5643120 0x5643201 5 (by decide +kernel)
theorem n09937 : Solved ⟨7,0x4828146452310f,0,0x0⟩ :=
  identify 1060 0xa987efdcb5642130 0x1056432 (by decide +kernel)
theorem n09935 : Solved ⟨6,0x28146452310f,1,0x1020000000000000000⟩ :=
  fork (s:=⟨6,0x28146452310f,1,0x1020000000000000000⟩) (includeChild 65 n09936 (includeChild 72 n09937 (noneLeft _))) (by decide +kernel)
theorem n09938 : Solved ⟨6,0x41146452310f,1,0x1000000000000000000⟩ :=
  smaller 0x543120 0x5643201 5 (by decide +kernel)
theorem n09939 : Solved ⟨6,0x48146452310f,1,0x0⟩ :=
  smaller 0x543120 0x5643201 5 (by decide +kernel)
theorem n09925 : Solved ⟨5,0x146452310f,2,0x1020000010401000000⟩ :=
  fork (s:=⟨5,0x146452310f,2,0x1020000010401000000⟩) (includeChild 24 n09926 (includeChild 34 n09931 (includeChild 40 n09935 (includeChild 65 n09938 (includeChild 72 n09939 (noneLeft _)))))) (by decide +kernel)
theorem n09941 : Solved ⟨6,0x22186452310f,1,0x1020000010000000000⟩ :=
  smaller 0x452310 0x6453120 4 (by decide +kernel)
theorem n09943 : Solved ⟨7,0x4128186452310f,0,0x1000000000000000000⟩ :=
  smaller 0x5643120 0x5643201 5 (by decide +kernel)
theorem n09944 : Solved ⟨7,0x4828186452310f,0,0x0⟩ :=
  identify 1130 0xcba987def4563210 0x2104563 (by decide +kernel)
theorem n09942 : Solved ⟨6,0x28186452310f,1,0x1020000000000000000⟩ :=
  fork (s:=⟨6,0x28186452310f,1,0x1020000000000000000⟩) (includeChild 65 n09943 (includeChild 72 n09944 (noneLeft _))) (by decide +kernel)
theorem n09945 : Solved ⟨6,0x41186452310f,1,0x1000000000000000000⟩ :=
  smaller 0x543120 0x5643201 5 (by decide +kernel)
theorem n09946 : Solved ⟨6,0x48186452310f,1,0x0⟩ :=
  smaller 0x543120 0x5643201 5 (by decide +kernel)
theorem n09940 : Solved ⟨5,0x186452310f,2,0x1020000010400000000⟩ :=
  fork (s:=⟨5,0x186452310f,2,0x1020000010400000000⟩) (includeChild 34 n09941 (includeChild 40 n09942 (includeChild 65 n09945 (includeChild 72 n09946 (noneLeft _))))) (by decide +kernel)
theorem n09947 : Solved ⟨5,0x226452310f,2,0x1020000010000000000⟩ :=
  smaller 0x42310 0x6453120 4 (by decide +kernel)
theorem n09948 : Solved ⟨5,0x286452310f,2,0x1020000000000000000⟩ :=
  smaller 0x42310 0x6453120 4 (by decide +kernel)
theorem n09949 : Solved ⟨5,0x416452310f,2,0x1000000000000000000⟩ :=
  smaller 0x43120 0x5643201 4 (by decide +kernel)
theorem n09950 : Solved ⟨5,0x486452310f,2,0x0⟩ :=
  smaller 0x43120 0x5643201 4 (by decide +kernel)
theorem n09924 : Solved ⟨4,0x6452310f,3,0x1020000010401100000⟩ :=
  fork (s:=⟨4,0x6452310f,3,0x1020000010401100000⟩) (includeChild 20 n09925 (includeChild 24 n09940 (includeChild 34 n09947 (includeChild 40 n09948 (includeChild 65 n09949 (includeChild 72 n09950 (noneLeft _))))))) (by decide +kernel)
theorem n09951 : Solved ⟨4,0x6852310f,3,0x120000001401100000⟩ :=
  smaller 0x3210 0x6542310 3 (by decide +kernel)
theorem n09762 : Solved ⟨3,0x52310f,5,0x111000001120000011401100000⟩ :=
  fork (s:=⟨3,0x52310f,5,0x111000001120000011401100000⟩) (includeChild 20 n09763 (includeChild 24 n09865 (includeChild 34 n09866 (includeChild 36 n09903 (includeChild 40 n09919 (includeChild 65 n09920 (includeChild 68 n09921 (includeChild 72 n09922 (includeChild 96 n09923 (includeChild 100 n09924 (includeChild 104 n09951 (noneLeft _)))))))))))) (by decide +kernel)
theorem n09952 : Solved ⟨3,0x54310f,5,0x105000001060000011401040000⟩ :=
  smaller 0x210 0x6543120 2 (by decide +kernel)
theorem n09953 : Solved ⟨3,0x58310f,5,0x15000000160000011400140000⟩ :=
  smaller 0x210 0x6542310 2 (by decide +kernel)
theorem n09954 : Solved ⟨3,0x60310f,6,0x0⟩ :=
  smaller 0x210 0x6453210 2 (by decide +kernel)
theorem n09955 : Solved ⟨3,0x62310f,5,0x101120000011001140000⟩ :=
  smaller 0x210 0x6453210 2 (by decide +kernel)
theorem n09956 : Solved ⟨3,0x64310f,5,0x101060000010401140000⟩ :=
  smaller 0x210 0x6453210 2 (by decide +kernel)
theorem n09957 : Solved ⟨3,0x68310f,5,0x100160000001401140000⟩ :=
  smaller 0x210 0x6453210 2 (by decide +kernel)
theorem n09958 : Solved ⟨2,0x320f,7,0x113011301160000011201120000⟩ :=
  smaller 0x10 0x6543201 1 (by decide +kernel)
theorem n09959 : Solved ⟨2,0x340f,7,0x107010701160000010601060000⟩ :=
  smaller 0x10 0x6543120 1 (by decide +kernel)
theorem n09960 : Solved ⟨2,0x380f,7,0x17001701160000001600160000⟩ :=
  smaller 0x10 0x6542310 1 (by decide +kernel)
theorem n09961 : Solved ⟨2,0x410f,8,0x1000101140000000000000000⟩ :=
  smaller 0x10 0x5643210 1 (by decide +kernel)
theorem n09962 : Solved ⟨2,0x420f,8,0x1000101100000000000000000⟩ :=
  smaller 0x10 0x5643210 1 (by decide +kernel)
theorem n09963 : Solved ⟨2,0x440f,8,0x1000101000000000000000000⟩ :=
  smaller 0x10 0x5643210 1 (by decide +kernel)
theorem n09964 : Solved ⟨2,0x480f,8,0x1000100000000000000000000⟩ :=
  smaller 0x10 0x5643210 1 (by decide +kernel)
theorem n09965 : Solved ⟨2,0x500f,8,0x1000000000000000000000000⟩ :=
  smaller 0x10 0x5643210 1 (by decide +kernel)
theorem n09966 : Solved ⟨2,0x510f,7,0x115000001140001011601140000⟩ :=
  smaller 0x10 0x5643210 1 (by decide +kernel)
theorem n09967 : Solved ⟨2,0x520f,7,0x113000001120001011601120000⟩ :=
  smaller 0x10 0x5643210 1 (by decide +kernel)
theorem n09968 : Solved ⟨2,0x540f,7,0x107000001060001011601060000⟩ :=
  smaller 0x10 0x5643210 1 (by decide +kernel)
theorem n09969 : Solved ⟨2,0x580f,7,0x17000000160001011600160000⟩ :=
  smaller 0x10 0x5643210 1 (by decide +kernel)
theorem n09970 : Solved ⟨2,0x600f,8,0x0⟩ :=
  smaller 0x10 0x6453210 1 (by decide +kernel)
theorem n09971 : Solved ⟨2,0x610f,7,0x101140001011401160000⟩ :=
  smaller 0x10 0x6453210 1 (by decide +kernel)
theorem n09972 : Solved ⟨2,0x620f,7,0x101120001011201160000⟩ :=
  smaller 0x10 0x6453210 1 (by decide +kernel)
theorem n09973 : Solved ⟨2,0x640f,7,0x101060001010601160000⟩ :=
  smaller 0x10 0x6453210 1 (by decide +kernel)
theorem n09974 : Solved ⟨2,0x680f,7,0x100160001001601160000⟩ :=
  smaller 0x10 0x6453210 1 (by decide +kernel)
theorem n09979 : Solved ⟨6,0x18141211700f,3,0x1160000011600000000⟩ :=
  overfull 4 (by decide +kernel)
theorem n09983 : Solved ⟨9,0x28242221141211700f,0,0x1160000000000000000⟩ :=
  overfull 5 (by decide +kernel)
theorem n09984 : Solved ⟨9,0x41242221141211700f,0,0x1140000000000000000⟩ :=
  identify 936 0xdcbfea9847362510 0x3621450 (by decide +kernel)
theorem n09985 : Solved ⟨9,0x42242221141211700f,0,0x1100000000000000000⟩ :=
  smaller 0x875642310 0x6543201 8 (by decide +kernel)
theorem n09986 : Solved ⟨9,0x44242221141211700f,0,0x1000000000000000000⟩ :=
  smaller 0x867534210 0x6543120 8 (by decide +kernel)
theorem n09987 : Solved ⟨9,0x48242221141211700f,0,0x0⟩ :=
  identify 960 0xfedcba9874635210 0x6321054 (by decide +kernel)
theorem n09982 : Solved ⟨8,0x242221141211700f,1,0x1160000010000000000⟩ :=
  fork (s:=⟨8,0x242221141211700f,1,0x1160000010000000000⟩) (includeChild 40 n09983 (includeChild 65 n09984 (includeChild 66 n09985 (includeChild 68 n09986 (includeChild 72 n09987 (noneLeft _)))))) (by decide +kernel)
theorem n09989 : Solved ⟨9,0x41282221141211700f,0,0x1140000000000000000⟩ :=
  identify 412 0xfedcba9874362510 0x6321045 (by decide +kernel)
theorem n09990 : Solved ⟨9,0x42282221141211700f,0,0x1100000000000000000⟩ :=
  smaller 0x875642310 0x6543201 8 (by decide +kernel)
theorem n09991 : Solved ⟨9,0x44282221141211700f,0,0x1000000000000000000⟩ :=
  identify 413 0xfedca9b873625410 0x6310245 (by decide +kernel)
theorem n09992 : Solved ⟨9,0x48282221141211700f,0,0x0⟩ :=
  smaller 0x843276510 0x6452310 8 (by decide +kernel)
theorem n09988 : Solved ⟨8,0x282221141211700f,1,0x1160000000000000000⟩ :=
  fork (s:=⟨8,0x282221141211700f,1,0x1160000000000000000⟩) (includeChild 65 n09989 (includeChild 66 n09990 (includeChild 68 n09991 (includeChild 72 n09992 (noneLeft _))))) (by decide +kernel)
theorem n09994 : Solved ⟨9,0x42412221141211700f,0,0x1100000000000000000⟩ :=
  identify 1050 0xdcba9ef465873210 0x3256410 (by decide +kernel)
theorem n09995 : Solved ⟨9,0x44412221141211700f,0,0x1000000000000000000⟩ :=
  identify 846 0xdcbefa9658743210 0x3562140 (by decide +kernel)
theorem n09996 : Solved ⟨9,0x48412221141211700f,0,0x0⟩ :=
  identify 1084 0xbadcef9486573210 0x2356140 (by decide +kernel)
theorem n09993 : Solved ⟨8,0x412221141211700f,1,0x1140000000000000000⟩ :=
  fork (s:=⟨8,0x412221141211700f,1,0x1140000000000000000⟩) (includeChild 66 n09994 (includeChild 68 n09995 (includeChild 72 n09996 (noneLeft _)))) (by decide +kernel)
theorem n09997 : Solved ⟨8,0x422221141211700f,1,0x1100000000000000000⟩ :=
  smaller 0x75642310 0x6543201 7 (by decide +kernel)
theorem n09999 : Solved ⟨9,0x48442221141211700f,0,0x0⟩ :=
  identify 886 0xdcefba9865743210 0x3562104 (by decide +kernel)
theorem n09998 : Solved ⟨8,0x442221141211700f,1,0x1000000000000000000⟩ :=
  fork (s:=⟨8,0x442221141211700f,1,0x1000000000000000000⟩) (includeChild 72 n09999 (noneLeft _)) (by decide +kernel)
theorem n10000 : Solved ⟨8,0x482221141211700f,1,0x0⟩ :=
  fork (s:=⟨8,0x482221141211700f,1,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n09981 : Solved ⟨7,0x2221141211700f,2,0x1160000011000000000⟩ :=
  fork (s:=⟨7,0x2221141211700f,2,0x1160000011000000000⟩) (includeChild 36 n09982 (includeChild 40 n09988 (includeChild 65 n09993 (includeChild 66 n09997 (includeChild 68 n09998 (includeChild 72 n10000 (noneLeft _))))))) (by decide +kernel)
theorem n10001 : Solved ⟨7,0x2421141211700f,2,0x1160000010000000000⟩ :=
  smaller 0x6534210 0x6543120 6 (by decide +kernel)
theorem n10004 : Solved ⟨9,0x42412821141211700f,0,0x1100000000000000000⟩ :=
  smaller 0x658743210 0x5643210 6 (by decide +kernel)
theorem n10005 : Solved ⟨9,0x44412821141211700f,0,0x1000000000000000000⟩ :=
  smaller 0x658743210 0x5643210 6 (by decide +kernel)
theorem n10006 : Solved ⟨9,0x48412821141211700f,0,0x0⟩ :=
  identify 1082 0xcba9efd436587210 0x2156340 (by decide +kernel)
theorem n10003 : Solved ⟨8,0x412821141211700f,1,0x1140000000000000000⟩ :=
  fork (s:=⟨8,0x412821141211700f,1,0x1140000000000000000⟩) (includeChild 66 n10004 (includeChild 68 n10005 (includeChild 72 n10006 (noneLeft _)))) (by decide +kernel)
theorem n10008 : Solved ⟨9,0x44422821141211700f,0,0x1000000000000000000⟩ :=
  smaller 0x658742310 0x5643201 6 (by decide +kernel)
theorem n10009 : Solved ⟨9,0x48422821141211700f,0,0x0⟩ :=
  identify 853 0xcbefa9d456783210 0x2561034 (by decide +kernel)
theorem n10007 : Solved ⟨8,0x422821141211700f,1,0x1100000000000000000⟩ :=
  fork (s:=⟨8,0x422821141211700f,1,0x1100000000000000000⟩) (includeChild 68 n10008 (includeChild 72 n10009 (noneLeft _))) (by decide +kernel)
theorem n10010 : Solved ⟨8,0x442821141211700f,1,0x1000000000000000000⟩ :=
  smaller 0x76534210 0x6543120 7 (by decide +kernel)
theorem n10011 : Solved ⟨8,0x482821141211700f,1,0x0⟩ :=
  fork (s:=⟨8,0x482821141211700f,1,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n10002 : Solved ⟨7,0x2821141211700f,2,0x1160000000000000000⟩ :=
  fork (s:=⟨7,0x2821141211700f,2,0x1160000000000000000⟩) (includeChild 65 n10003 (includeChild 66 n10007 (includeChild 68 n10010 (includeChild 72 n10011 (noneLeft _))))) (by decide +kernel)
theorem n10013 : Solved ⟨8,0x424121141211700f,1,0x1100000000000000000⟩ :=
  smaller 0x57643210 0x5643210 6 (by decide +kernel)
theorem n10014 : Solved ⟨8,0x444121141211700f,1,0x1000000000000000000⟩ :=
  smaller 0x57643210 0x5643210 6 (by decide +kernel)
theorem n10015 : Solved ⟨8,0x484121141211700f,1,0x0⟩ :=
  smaller 0x57643210 0x5643210 6 (by decide +kernel)
theorem n10012 : Solved ⟨7,0x4121141211700f,2,0x1140000000000000000⟩ :=
  fork (s:=⟨7,0x4121141211700f,2,0x1140000000000000000⟩) (includeChild 66 n10013 (includeChild 68 n10014 (includeChild 72 n10015 (noneLeft _)))) (by decide +kernel)
theorem n10017 : Solved ⟨8,0x444221141211700f,1,0x1000000000000000000⟩ :=
  smaller 0x57642310 0x5643201 6 (by decide +kernel)
theorem n10018 : Solved ⟨8,0x484221141211700f,1,0x0⟩ :=
  smaller 0x57642310 0x5643201 6 (by decide +kernel)
theorem n10016 : Solved ⟨7,0x4221141211700f,2,0x1100000000000000000⟩ :=
  fork (s:=⟨7,0x4221141211700f,2,0x1100000000000000000⟩) (includeChild 68 n10017 (includeChild 72 n10018 (noneLeft _))) (by decide +kernel)
theorem n10019 : Solved ⟨7,0x4421141211700f,2,0x1000000000000000000⟩ :=
  smaller 0x6534210 0x6543120 6 (by decide +kernel)
theorem n10020 : Solved ⟨7,0x4821141211700f,2,0x0⟩ :=
  fork (s:=⟨7,0x4821141211700f,2,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n09980 : Solved ⟨6,0x21141211700f,3,0x1160000011400000000⟩ :=
  fork (s:=⟨6,0x21141211700f,3,0x1160000011400000000⟩) (includeChild 34 n09981 (includeChild 36 n10001 (includeChild 40 n10002 (includeChild 65 n10012 (includeChild 66 n10016 (includeChild 68 n10019 (includeChild 72 n10020 (noneLeft _)))))))) (by decide +kernel)
theorem n10021 : Solved ⟨6,0x22141211700f,3,0x1160000011000000000⟩ :=
  smaller 0x542310 0x6543201 5 (by decide +kernel)
theorem n10022 : Solved ⟨6,0x24141211700f,3,0x1160000010000000000⟩ :=
  smaller 0x534210 0x6543120 5 (by decide +kernel)
theorem n10024 : Solved ⟨7,0x4128141211700f,2,0x1140000000000000000⟩ :=
  smaller 0x5643210 0x5643210 5 (by decide +kernel)
theorem n10025 : Solved ⟨7,0x4228141211700f,2,0x1100000000000000000⟩ :=
  smaller 0x5643210 0x5643210 5 (by decide +kernel)
theorem n10026 : Solved ⟨7,0x4428141211700f,2,0x1000000000000000000⟩ :=
  smaller 0x5643210 0x5643210 5 (by decide +kernel)
theorem n10027 : Solved ⟨7,0x4828141211700f,2,0x0⟩ :=
  fork (s:=⟨7,0x4828141211700f,2,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n10023 : Solved ⟨6,0x28141211700f,3,0x1160000000000000000⟩ :=
  fork (s:=⟨6,0x28141211700f,3,0x1160000000000000000⟩) (includeChild 65 n10024 (includeChild 66 n10025 (includeChild 68 n10026 (includeChild 72 n10027 (noneLeft _))))) (by decide +kernel)
theorem n10028 : Solved ⟨6,0x41141211700f,3,0x1140000000000000000⟩ :=
  smaller 0x543210 0x5643210 5 (by decide +kernel)
theorem n10029 : Solved ⟨6,0x42141211700f,3,0x1100000000000000000⟩ :=
  smaller 0x543210 0x5643210 5 (by decide +kernel)
theorem n10030 : Solved ⟨6,0x44141211700f,3,0x1000000000000000000⟩ :=
  smaller 0x543210 0x5643210 5 (by decide +kernel)
theorem n10031 : Solved ⟨6,0x48141211700f,3,0x0⟩ :=
  smaller 0x543210 0x5643210 5 (by decide +kernel)
theorem n09978 : Solved ⟨5,0x141211700f,4,0x1160000011601000000⟩ :=
  fork (s:=⟨5,0x141211700f,4,0x1160000011601000000⟩) (includeChild 24 n09979 (includeChild 33 n09980 (includeChild 34 n10021 (includeChild 36 n10022 (includeChild 40 n10023 (includeChild 65 n10028 (includeChild 66 n10029 (includeChild 68 n10030 (includeChild 72 n10031 (noneLeft _)))))))))) (by decide +kernel)
theorem n10032 : Solved ⟨5,0x181211700f,4,0x1160000011600000000⟩ :=
  smaller 0x43210 0x6542310 4 (by decide +kernel)
theorem n10035 : Solved ⟨7,0x2422211211700f,2,0x1160000010000000000⟩ :=
  smaller 0x3265410 0x6453210 4 (by decide +kernel)
theorem n10036 : Solved ⟨7,0x2822211211700f,2,0x1160000000000000000⟩ :=
  smaller 0x3265410 0x6453210 4 (by decide +kernel)
theorem n10039 : Solved ⟨9,0x44424122211211700f,0,0x1000000000000000000⟩ :=
  smaller 0x548763210 0x5643210 6 (by decide +kernel)
theorem n10040 : Solved ⟨9,0x48424122211211700f,0,0x0⟩ :=
  smaller 0x548763210 0x5643210 6 (by decide +kernel)
theorem n10038 : Solved ⟨8,0x424122211211700f,1,0x1100000000000000000⟩ :=
  fork (s:=⟨8,0x424122211211700f,1,0x1100000000000000000⟩) (includeChild 68 n10039 (includeChild 72 n10040 (noneLeft _))) (by decide +kernel)
theorem n10042 : Solved ⟨9,0x48444122211211700f,0,0x0⟩ :=
  smaller 0x543287610 0x5463120 4 (by decide +kernel)
theorem n10041 : Solved ⟨8,0x444122211211700f,1,0x1000000000000000000⟩ :=
  fork (s:=⟨8,0x444122211211700f,1,0x1000000000000000000⟩) (includeChild 72 n10042 (noneLeft _)) (by decide +kernel)
theorem n10043 : Solved ⟨8,0x484122211211700f,1,0x0⟩ :=
  smaller 0x76543210 0x6542310 7 (by decide +kernel)
theorem n10037 : Solved ⟨7,0x4122211211700f,2,0x1140000000000000000⟩ :=
  fork (s:=⟨7,0x4122211211700f,2,0x1140000000000000000⟩) (includeChild 66 n10038 (includeChild 68 n10041 (includeChild 72 n10043 (noneLeft _)))) (by decide +kernel)
theorem n10044 : Solved ⟨7,0x4222211211700f,2,0x1100000000000000000⟩ :=
  smaller 0x6452310 0x6543201 6 (by decide +kernel)
theorem n10046 : Solved ⟨8,0x484422211211700f,1,0x0⟩ :=
  fork (s:=⟨8,0x484422211211700f,1,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n10045 : Solved ⟨7,0x4422211211700f,2,0x1000000000000000000⟩ :=
  fork (s:=⟨7,0x4422211211700f,2,0x1000000000000000000⟩) (includeChild 72 n10046 (noneLeft _)) (by decide +kernel)
theorem n10047 : Solved ⟨7,0x4822211211700f,2,0x0⟩ :=
  smaller 0x6543210 0x6542310 6 (by decide +kernel)
theorem n10034 : Solved ⟨6,0x22211211700f,3,0x1160000011000000000⟩ :=
  fork (s:=⟨6,0x22211211700f,3,0x1160000011000000000⟩) (includeChild 36 n10035 (includeChild 40 n10036 (includeChild 65 n10037 (includeChild 66 n10044 (includeChild 68 n10045 (includeChild 72 n10047 (noneLeft _))))))) (by decide +kernel)
theorem n10049 : Solved ⟨7,0x2824211211700f,2,0x1160000000000000000⟩ :=
  smaller 0x3265410 0x6453120 4 (by decide +kernel)
theorem n10051 : Solved ⟨8,0x424124211211700f,1,0x1100000000000000000⟩ :=
  smaller 0x54763210 0x5643210 5 (by decide +kernel)
theorem n10052 : Solved ⟨8,0x444124211211700f,1,0x1000000000000000000⟩ :=
  smaller 0x76325410 0x6453120 7 (by decide +kernel)
theorem n10053 : Solved ⟨8,0x484124211211700f,1,0x0⟩ :=
  fork (s:=⟨8,0x484124211211700f,1,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n10050 : Solved ⟨7,0x4124211211700f,2,0x1140000000000000000⟩ :=
  fork (s:=⟨7,0x4124211211700f,2,0x1140000000000000000⟩) (includeChild 66 n10051 (includeChild 68 n10052 (includeChild 72 n10053 (noneLeft _)))) (by decide +kernel)
theorem n10056 : Solved ⟨9,0x48444224211211700f,0,0x0⟩ :=
  smaller 0x548762310 0x5643201 6 (by decide +kernel)
theorem n10055 : Solved ⟨8,0x444224211211700f,1,0x1000000000000000000⟩ :=
  fork (s:=⟨8,0x444224211211700f,1,0x1000000000000000000⟩) (includeChild 72 n10056 (noneLeft _)) (by decide +kernel)
theorem n10057 : Solved ⟨8,0x484224211211700f,1,0x0⟩ :=
  fork (s:=⟨8,0x484224211211700f,1,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n10054 : Solved ⟨7,0x4224211211700f,2,0x1100000000000000000⟩ :=
  fork (s:=⟨7,0x4224211211700f,2,0x1100000000000000000⟩) (includeChild 68 n10055 (includeChild 72 n10057 (noneLeft _))) (by decide +kernel)
theorem n10058 : Solved ⟨7,0x4424211211700f,2,0x1000000000000000000⟩ :=
  smaller 0x6325410 0x6453120 6 (by decide +kernel)
theorem n10059 : Solved ⟨7,0x4824211211700f,2,0x0⟩ :=
  fork (s:=⟨7,0x4824211211700f,2,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n10048 : Solved ⟨6,0x24211211700f,3,0x1160000010000000000⟩ :=
  fork (s:=⟨6,0x24211211700f,3,0x1160000010000000000⟩) (includeChild 40 n10049 (includeChild 65 n10050 (includeChild 66 n10054 (includeChild 68 n10058 (includeChild 72 n10059 (noneLeft _)))))) (by decide +kernel)
theorem n10060 : Solved ⟨6,0x28211211700f,3,0x1160000000000000000⟩ :=
  smaller 0x543210 0x6542310 5 (by decide +kernel)
theorem n10062 : Solved ⟨7,0x4241211211700f,2,0x1100000000000000000⟩ :=
  smaller 0x4653210 0x5643210 5 (by decide +kernel)
theorem n10063 : Solved ⟨7,0x4441211211700f,2,0x1000000000000000000⟩ :=
  smaller 0x4653210 0x5643210 5 (by decide +kernel)
theorem n10064 : Solved ⟨7,0x4841211211700f,2,0x0⟩ :=
  smaller 0x4653210 0x5643210 5 (by decide +kernel)
theorem n10061 : Solved ⟨6,0x41211211700f,3,0x1140000000000000000⟩ :=
  fork (s:=⟨6,0x41211211700f,3,0x1140000000000000000⟩) (includeChild 66 n10062 (includeChild 68 n10063 (includeChild 72 n10064 (noneLeft _)))) (by decide +kernel)
theorem n10066 : Solved ⟨7,0x4442211211700f,2,0x1000000000000000000⟩ :=
  smaller 0x4652310 0x5643201 5 (by decide +kernel)
theorem n10067 : Solved ⟨7,0x4842211211700f,2,0x0⟩ :=
  smaller 0x6543210 0x6542310 6 (by decide +kernel)
theorem n10065 : Solved ⟨6,0x42211211700f,3,0x1100000000000000000⟩ :=
  fork (s:=⟨6,0x42211211700f,3,0x1100000000000000000⟩) (includeChild 68 n10066 (includeChild 72 n10067 (noneLeft _))) (by decide +kernel)
theorem n10069 : Solved ⟨7,0x4844211211700f,2,0x0⟩ :=
  fork (s:=⟨7,0x4844211211700f,2,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n10068 : Solved ⟨6,0x44211211700f,3,0x1000000000000000000⟩ :=
  fork (s:=⟨6,0x44211211700f,3,0x1000000000000000000⟩) (includeChild 72 n10069 (noneLeft _)) (by decide +kernel)
theorem n10070 : Solved ⟨6,0x48211211700f,3,0x0⟩ :=
  smaller 0x543210 0x6542310 5 (by decide +kernel)
theorem n10033 : Solved ⟨5,0x211211700f,4,0x1160000011400000000⟩ :=
  fork (s:=⟨5,0x211211700f,4,0x1160000011400000000⟩) (includeChild 34 n10034 (includeChild 36 n10048 (includeChild 40 n10060 (includeChild 65 n10061 (includeChild 66 n10065 (includeChild 68 n10068 (includeChild 72 n10070 (noneLeft _)))))))) (by decide +kernel)
theorem n10071 : Solved ⟨5,0x221211700f,4,0x1160000011000000000⟩ :=
  smaller 0x42310 0x6543201 4 (by decide +kernel)
theorem n10074 : Solved ⟨7,0x4128241211700f,2,0x1140000000000000000⟩ :=
  smaller 0x5463210 0x5643210 4 (by decide +kernel)
theorem n10075 : Solved ⟨7,0x4228241211700f,2,0x1100000000000000000⟩ :=
  smaller 0x5463210 0x5643210 4 (by decide +kernel)
theorem n10076 : Solved ⟨7,0x4428241211700f,2,0x1000000000000000000⟩ :=
  smaller 0x6325410 0x6451032 6 (by decide +kernel)
theorem n10077 : Solved ⟨7,0x4828241211700f,2,0x0⟩ :=
  smaller 0x6453210 0x6542310 6 (by decide +kernel)
theorem n10073 : Solved ⟨6,0x28241211700f,3,0x1160000000000000000⟩ :=
  fork (s:=⟨6,0x28241211700f,3,0x1160000000000000000⟩) (includeChild 65 n10074 (includeChild 66 n10075 (includeChild 68 n10076 (includeChild 72 n10077 (noneLeft _))))) (by decide +kernel)
theorem n10078 : Solved ⟨6,0x41241211700f,3,0x1140000000000000000⟩ :=
  smaller 0x453210 0x5643210 4 (by decide +kernel)
theorem n10079 : Solved ⟨6,0x42241211700f,3,0x1100000000000000000⟩ :=
  smaller 0x453210 0x5643210 4 (by decide +kernel)
theorem n10081 : Solved ⟨7,0x4844241211700f,2,0x0⟩ :=
  smaller 0x4653210 0x5643210 5 (by decide +kernel)
theorem n10080 : Solved ⟨6,0x44241211700f,3,0x1000000000000000000⟩ :=
  fork (s:=⟨6,0x44241211700f,3,0x1000000000000000000⟩) (includeChild 72 n10081 (noneLeft _)) (by decide +kernel)
theorem n10082 : Solved ⟨6,0x48241211700f,3,0x0⟩ :=
  fork (s:=⟨6,0x48241211700f,3,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n10072 : Solved ⟨5,0x241211700f,4,0x1160000010000000000⟩ :=
  fork (s:=⟨5,0x241211700f,4,0x1160000010000000000⟩) (includeChild 40 n10073 (includeChild 65 n10078 (includeChild 66 n10079 (includeChild 68 n10080 (includeChild 72 n10082 (noneLeft _)))))) (by decide +kernel)
theorem n10083 : Solved ⟨5,0x281211700f,4,0x1160000000000000000⟩ :=
  smaller 0x43210 0x6542310 4 (by decide +kernel)
theorem n10084 : Solved ⟨5,0x411211700f,4,0x1140000000000000000⟩ :=
  smaller 0x43210 0x5643210 4 (by decide +kernel)
theorem n10085 : Solved ⟨5,0x421211700f,4,0x1100000000000000000⟩ :=
  smaller 0x43210 0x5643210 4 (by decide +kernel)
theorem n10086 : Solved ⟨5,0x441211700f,4,0x1000000000000000000⟩ :=
  smaller 0x43210 0x5643210 4 (by decide +kernel)
theorem n10087 : Solved ⟨5,0x481211700f,4,0x0⟩ :=
  smaller 0x43210 0x5643210 4 (by decide +kernel)
theorem n09977 : Solved ⟨4,0x1211700f,5,0x1160000011601100000⟩ :=
  fork (s:=⟨4,0x1211700f,5,0x1160000011601100000⟩) (includeChild 20 n09978 (includeChild 24 n10032 (includeChild 33 n10033 (includeChild 34 n10071 (includeChild 36 n10072 (includeChild 40 n10083 (includeChild 65 n10084 (includeChild 66 n10085 (includeChild 68 n10086 (includeChild 72 n10087 (noneLeft _))))))))))) (by decide +kernel)
theorem n10088 : Solved ⟨4,0x1411700f,5,0x1160000011601000000⟩ :=
  smaller 0x3210 0x6543120 3 (by decide +kernel)
theorem n10089 : Solved ⟨4,0x1811700f,5,0x1160000011600000000⟩ :=
  smaller 0x3210 0x6542310 3 (by decide +kernel)
theorem n10091 : Solved ⟨5,0x222111700f,4,0x1160000011000000000⟩ :=
  smaller 0x24310 0x6453210 3 (by decide +kernel)
theorem n10092 : Solved ⟨5,0x242111700f,4,0x1160000010000000000⟩ :=
  smaller 0x24310 0x6453210 3 (by decide +kernel)
theorem n10093 : Solved ⟨5,0x282111700f,4,0x1160000000000000000⟩ :=
  smaller 0x24310 0x6453210 3 (by decide +kernel)
theorem n10095 : Solved ⟨6,0x42412111700f,3,0x1100000000000000000⟩ :=
  smaller 0x354210 0x5643210 4 (by decide +kernel)
theorem n10096 : Solved ⟨6,0x44412111700f,3,0x1000000000000000000⟩ :=
  smaller 0x354210 0x5643210 4 (by decide +kernel)
theorem n10097 : Solved ⟨6,0x48412111700f,3,0x0⟩ :=
  smaller 0x354210 0x5643210 4 (by decide +kernel)
theorem n10094 : Solved ⟨5,0x412111700f,4,0x1140000000000000000⟩ :=
  fork (s:=⟨5,0x412111700f,4,0x1140000000000000000⟩) (includeChild 66 n10095 (includeChild 68 n10096 (includeChild 72 n10097 (noneLeft _)))) (by decide +kernel)
theorem n10099 : Solved ⟨6,0x44422111700f,3,0x1000000000000000000⟩ :=
  smaller 0x325410 0x5463201 3 (by decide +kernel)
theorem n10100 : Solved ⟨6,0x48422111700f,3,0x0⟩ :=
  smaller 0x543210 0x6542310 5 (by decide +kernel)
theorem n10098 : Solved ⟨5,0x422111700f,4,0x1100000000000000000⟩ :=
  fork (s:=⟨5,0x422111700f,4,0x1100000000000000000⟩) (includeChild 68 n10099 (includeChild 72 n10100 (noneLeft _))) (by decide +kernel)
theorem n10101 : Solved ⟨5,0x442111700f,4,0x1000000000000000000⟩ :=
  smaller 0x43210 0x6543120 4 (by decide +kernel)
theorem n10102 : Solved ⟨5,0x482111700f,4,0x0⟩ :=
  smaller 0x43210 0x6542310 4 (by decide +kernel)
theorem n10090 : Solved ⟨4,0x2111700f,5,0x1160000011400000000⟩ :=
  fork (s:=⟨4,0x2111700f,5,0x1160000011400000000⟩) (includeChild 34 n10091 (includeChild 36 n10092 (includeChild 40 n10093 (includeChild 65 n10094 (includeChild 66 n10098 (includeChild 68 n10101 (includeChild 72 n10102 (noneLeft _)))))))) (by decide +kernel)
theorem n10104 : Solved ⟨5,0x242211700f,4,0x1160000010000000000⟩ :=
  smaller 0x24310 0x6453201 3 (by decide +kernel)
theorem n10105 : Solved ⟨5,0x282211700f,4,0x1160000000000000000⟩ :=
  smaller 0x43210 0x6542310 4 (by decide +kernel)
theorem n10106 : Solved ⟨5,0x412211700f,4,0x1140000000000000000⟩ :=
  smaller 0x34210 0x5643210 3 (by decide +kernel)
theorem n10107 : Solved ⟨5,0x422211700f,4,0x1100000000000000000⟩ :=
  smaller 0x42310 0x6453201 4 (by decide +kernel)
theorem n10109 : Solved ⟨6,0x48442211700f,3,0x0⟩ :=
  smaller 0x354210 0x5643120 4 (by decide +kernel)
theorem n10108 : Solved ⟨5,0x442211700f,4,0x1000000000000000000⟩ :=
  fork (s:=⟨5,0x442211700f,4,0x1000000000000000000⟩) (includeChild 72 n10109 (noneLeft _)) (by decide +kernel)
theorem n10110 : Solved ⟨5,0x482211700f,4,0x0⟩ :=
  smaller 0x43210 0x6542310 4 (by decide +kernel)
theorem n10103 : Solved ⟨4,0x2211700f,5,0x1160000011000000000⟩ :=
  fork (s:=⟨4,0x2211700f,5,0x1160000011000000000⟩) (includeChild 36 n10104 (includeChild 40 n10105 (includeChild 65 n10106 (includeChild 66 n10107 (includeChild 68 n10108 (includeChild 72 n10110 (noneLeft _))))))) (by decide +kernel)
theorem n10111 : Solved ⟨4,0x2411700f,5,0x1160000010000000000⟩ :=
  smaller 0x3210 0x6543120 3 (by decide +kernel)
theorem n10112 : Solved ⟨4,0x2811700f,5,0x1160000000000000000⟩ :=
  smaller 0x3210 0x6542310 3 (by decide +kernel)
theorem n10113 : Solved ⟨4,0x4111700f,5,0x1140000000000000000⟩ :=
  smaller 0x3210 0x5643210 3 (by decide +kernel)
theorem n10114 : Solved ⟨4,0x4211700f,5,0x1100000000000000000⟩ :=
  smaller 0x3210 0x5643210 3 (by decide +kernel)
theorem n10115 : Solved ⟨4,0x4411700f,5,0x1000000000000000000⟩ :=
  smaller 0x3210 0x5643210 3 (by decide +kernel)
theorem n10116 : Solved ⟨4,0x4811700f,5,0x0⟩ :=
  smaller 0x3210 0x5643210 3 (by decide +kernel)
theorem n09976 : Solved ⟨3,0x11700f,6,0x1160000011601140000⟩ :=
  fork (s:=⟨3,0x11700f,6,0x1160000011601140000⟩) (includeChild 18 n09977 (includeChild 20 n10088 (includeChild 24 n10089 (includeChild 33 n10090 (includeChild 34 n10103 (includeChild 36 n10111 (includeChild 40 n10112 (includeChild 65 n10113 (includeChild 66 n10114 (includeChild 68 n10115 (includeChild 72 n10116 (noneLeft _)))))))))))) (by decide +kernel)
theorem n10117 : Solved ⟨3,0x12700f,6,0x1160000011601100000⟩ :=
  smaller 0x210 0x6543201 2 (by decide +kernel)
theorem n10118 : Solved ⟨3,0x14700f,6,0x1160000011601000000⟩ :=
  smaller 0x210 0x6543120 2 (by decide +kernel)
theorem n10119 : Solved ⟨3,0x18700f,6,0x1160000011600000000⟩ :=
  smaller 0x210 0x6542310 2 (by decide +kernel)
theorem n10120 : Solved ⟨3,0x21700f,6,0x1160000011400000000⟩ :=
  smaller 0x210 0x6453210 2 (by decide +kernel)
theorem n10121 : Solved ⟨3,0x22700f,6,0x1160000011000000000⟩ :=
  smaller 0x210 0x6453210 2 (by decide +kernel)
theorem n10122 : Solved ⟨3,0x24700f,6,0x1160000010000000000⟩ :=
  smaller 0x210 0x6453210 2 (by decide +kernel)
theorem n10123 : Solved ⟨3,0x28700f,6,0x1160000000000000000⟩ :=
  smaller 0x210 0x6453210 2 (by decide +kernel)
theorem n10124 : Solved ⟨3,0x41700f,6,0x1140000000000000000⟩ :=
  smaller 0x210 0x5643210 2 (by decide +kernel)
theorem n10125 : Solved ⟨3,0x42700f,6,0x1100000000000000000⟩ :=
  smaller 0x210 0x5643210 2 (by decide +kernel)
theorem n10126 : Solved ⟨3,0x44700f,6,0x1000000000000000000⟩ :=
  smaller 0x210 0x5643210 2 (by decide +kernel)
theorem n10127 : Solved ⟨3,0x48700f,6,0x0⟩ :=
  smaller 0x210 0x5643210 2 (by decide +kernel)
theorem n09975 : Solved ⟨2,0x700f,7,0x1160000011601160000⟩ :=
  fork (s:=⟨2,0x700f,7,0x1160000011601160000⟩) (includeChild 17 n09976 (includeChild 18 n10117 (includeChild 20 n10118 (includeChild 24 n10119 (includeChild 33 n10120 (includeChild 34 n10121 (includeChild 36 n10122 (includeChild 40 n10123 (includeChild 65 n10124 (includeChild 66 n10125 (includeChild 68 n10126 (includeChild 72 n10127 (noneLeft _))))))))))))) (by decide +kernel)
end Prism.Frontier
end

section
set_option genInjectivity false
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 16384
namespace Prism.Frontier
theorem n10134 : Solved ⟨8,0x282422181412710f,0,0x1140000000000000000⟩ :=
  identify 1052 0xfed98cba47362510 0x6032145 (by decide +kernel)
theorem n10135 : Solved ⟨8,0x422422181412710f,0,0x1100000000000000000⟩ :=
  identify 927 0xfecb98ad74635210 0x6302514 (by decide +kernel)
theorem n10136 : Solved ⟨8,0x442422181412710f,0,0x1000000000000000000⟩ :=
  smaller 0x75642310 0x6543120 7 (by decide +kernel)
theorem n10137 : Solved ⟨8,0x482422181412710f,0,0x0⟩ :=
  identify 1058 0xfe98bacd76352410 0x6021354 (by decide +kernel)
theorem n10133 : Solved ⟨7,0x2422181412710f,1,0x1140000010000000000⟩ :=
  fork (s:=⟨7,0x2422181412710f,1,0x1140000010000000000⟩) (includeChild 40 n10134 (includeChild 66 n10135 (includeChild 68 n10136 (includeChild 72 n10137 (noneLeft _))))) (by decide +kernel)
theorem n10138 : Solved ⟨7,0x2822181412710f,1,0x1140000000000000000⟩ :=
  smaller 0x6534210 0x6542310 6 (by decide +kernel)
theorem n10140 : Solved ⟨8,0x444222181412710f,0,0x1000000000000000000⟩ :=
  smaller 0x57643210 0x5643210 6 (by decide +kernel)
theorem n10141 : Solved ⟨8,0x484222181412710f,0,0x0⟩ :=
  smaller 0x57643210 0x5643210 6 (by decide +kernel)
theorem n10139 : Solved ⟨7,0x4222181412710f,1,0x1100000000000000000⟩ :=
  fork (s:=⟨7,0x4222181412710f,1,0x1100000000000000000⟩) (includeChild 68 n10140 (includeChild 72 n10141 (noneLeft _))) (by decide +kernel)
theorem n10143 : Solved ⟨8,0x484422181412710f,0,0x0⟩ :=
  smaller 0x57642310 0x5643120 6 (by decide +kernel)
theorem n10142 : Solved ⟨7,0x4422181412710f,1,0x1000000000000000000⟩ :=
  fork (s:=⟨7,0x4422181412710f,1,0x1000000000000000000⟩) (includeChild 72 n10143 (noneLeft _)) (by decide +kernel)
theorem n10144 : Solved ⟨7,0x4822181412710f,1,0x0⟩ :=
  smaller 0x6534210 0x6542310 6 (by decide +kernel)
theorem n10132 : Solved ⟨6,0x22181412710f,2,0x1140000011000000000⟩ :=
  fork (s:=⟨6,0x22181412710f,2,0x1140000011000000000⟩) (includeChild 36 n10133 (includeChild 40 n10138 (includeChild 66 n10139 (includeChild 68 n10142 (includeChild 72 n10144 (noneLeft _)))))) (by decide +kernel)
theorem n10145 : Solved ⟨6,0x24181412710f,2,0x1140000010000000000⟩ :=
  smaller 0x542310 0x6543120 5 (by decide +kernel)
theorem n10146 : Solved ⟨6,0x28181412710f,2,0x1140000000000000000⟩ :=
  smaller 0x534210 0x6542310 5 (by decide +kernel)
theorem n10147 : Solved ⟨6,0x42181412710f,2,0x1100000000000000000⟩ :=
  smaller 0x543210 0x5643210 5 (by decide +kernel)
theorem n10148 : Solved ⟨6,0x44181412710f,2,0x1000000000000000000⟩ :=
  smaller 0x543210 0x5643210 5 (by decide +kernel)
theorem n10149 : Solved ⟨6,0x48181412710f,2,0x0⟩ :=
  smaller 0x543210 0x5643210 5 (by decide +kernel)
theorem n10131 : Solved ⟨5,0x181412710f,3,0x1140000011400000000⟩ :=
  fork (s:=⟨5,0x181412710f,3,0x1140000011400000000⟩) (includeChild 34 n10132 (includeChild 36 n10145 (includeChild 40 n10146 (includeChild 66 n10147 (includeChild 68 n10148 (includeChild 72 n10149 (noneLeft _))))))) (by decide +kernel)
theorem n10152 : Solved ⟨7,0x2824221412710f,1,0x1140000000000000000⟩ :=
  smaller 0x3265410 0x6453210 4 (by decide +kernel)
theorem n10153 : Solved ⟨7,0x4224221412710f,1,0x1100000000000000000⟩ :=
  smaller 0x5364201 0x3216540 4 (by decide +kernel)
theorem n10154 : Solved ⟨7,0x4424221412710f,1,0x1000000000000000000⟩ :=
  smaller 0x6452310 0x6543120 6 (by decide +kernel)
theorem n10155 : Solved ⟨7,0x4824221412710f,1,0x0⟩ :=
  fork (s:=⟨7,0x4824221412710f,1,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n10151 : Solved ⟨6,0x24221412710f,2,0x1140000010000000000⟩ :=
  fork (s:=⟨6,0x24221412710f,2,0x1140000010000000000⟩) (includeChild 40 n10152 (includeChild 66 n10153 (includeChild 68 n10154 (includeChild 72 n10155 (noneLeft _))))) (by decide +kernel)
theorem n10157 : Solved ⟨7,0x4228221412710f,1,0x1100000000000000000⟩ :=
  smaller 0x5364201 0x3216540 4 (by decide +kernel)
theorem n10159 : Solved ⟨8,0x484428221412710f,0,0x0⟩ :=
  identify 1061 0x98befdac63457201 0x256413 (by decide +kernel)
theorem n10158 : Solved ⟨7,0x4428221412710f,1,0x1000000000000000000⟩ :=
  fork (s:=⟨7,0x4428221412710f,1,0x1000000000000000000⟩) (includeChild 72 n10159 (noneLeft _)) (by decide +kernel)
theorem n10160 : Solved ⟨7,0x4828221412710f,1,0x0⟩ :=
  smaller 0x6325410 0x6452310 6 (by decide +kernel)
theorem n10156 : Solved ⟨6,0x28221412710f,2,0x1140000000000000000⟩ :=
  fork (s:=⟨6,0x28221412710f,2,0x1140000000000000000⟩) (includeChild 66 n10157 (includeChild 68 n10158 (includeChild 72 n10160 (noneLeft _)))) (by decide +kernel)
theorem n10161 : Solved ⟨6,0x42221412710f,2,0x1100000000000000000⟩ :=
  smaller 0x354201 0x3216540 4 (by decide +kernel)
theorem n10162 : Solved ⟨6,0x44221412710f,2,0x1000000000000000000⟩ :=
  smaller 0x534201 0x3216540 5 (by decide +kernel)
theorem n10163 : Solved ⟨6,0x48221412710f,2,0x0⟩ :=
  fork (s:=⟨6,0x48221412710f,2,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n10150 : Solved ⟨5,0x221412710f,3,0x1140000011000000000⟩ :=
  fork (s:=⟨5,0x221412710f,3,0x1140000011000000000⟩) (includeChild 36 n10151 (includeChild 40 n10156 (includeChild 66 n10161 (includeChild 68 n10162 (includeChild 72 n10163 (noneLeft _)))))) (by decide +kernel)
theorem n10164 : Solved ⟨5,0x241412710f,3,0x1140000010000000000⟩ :=
  smaller 0x42310 0x6543120 4 (by decide +kernel)
theorem n10166 : Solved ⟨6,0x42281412710f,2,0x1100000000000000000⟩ :=
  smaller 0x453210 0x5643210 4 (by decide +kernel)
theorem n10167 : Solved ⟨6,0x44281412710f,2,0x1000000000000000000⟩ :=
  smaller 0x453210 0x5643210 4 (by decide +kernel)
theorem n10168 : Solved ⟨6,0x48281412710f,2,0x0⟩ :=
  fork (s:=⟨6,0x48281412710f,2,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n10165 : Solved ⟨5,0x281412710f,3,0x1140000000000000000⟩ :=
  fork (s:=⟨5,0x281412710f,3,0x1140000000000000000⟩) (includeChild 66 n10166 (includeChild 68 n10167 (includeChild 72 n10168 (noneLeft _)))) (by decide +kernel)
theorem n10169 : Solved ⟨5,0x421412710f,3,0x1100000000000000000⟩ :=
  smaller 0x43210 0x5643210 4 (by decide +kernel)
theorem n10170 : Solved ⟨5,0x441412710f,3,0x1000000000000000000⟩ :=
  smaller 0x43210 0x5643210 4 (by decide +kernel)
theorem n10171 : Solved ⟨5,0x481412710f,3,0x0⟩ :=
  smaller 0x43210 0x5643210 4 (by decide +kernel)
theorem n10130 : Solved ⟨4,0x1412710f,4,0x1140000011401000000⟩ :=
  fork (s:=⟨4,0x1412710f,4,0x1140000011401000000⟩) (includeChild 24 n10131 (includeChild 34 n10150 (includeChild 36 n10164 (includeChild 40 n10165 (includeChild 66 n10169 (includeChild 68 n10170 (includeChild 72 n10171 (noneLeft _)))))))) (by decide +kernel)
theorem n10172 : Solved ⟨4,0x1812710f,4,0x1140000011400000000⟩ :=
  smaller 0x3210 0x6542310 3 (by decide +kernel)
theorem n10173 : Solved ⟨4,0x2212710f,4,0x1140000011000000000⟩ :=
  smaller 0x3201 0x3216540 3 (by decide +kernel)
theorem n10175 : Solved ⟨5,0x282412710f,3,0x1140000000000000000⟩ :=
  smaller 0x24310 0x6453120 3 (by decide +kernel)
theorem n10176 : Solved ⟨5,0x422412710f,3,0x1100000000000000000⟩ :=
  smaller 0x34210 0x5643210 3 (by decide +kernel)
theorem n10177 : Solved ⟨5,0x442412710f,3,0x1000000000000000000⟩ :=
  smaller 0x42310 0x6453120 4 (by decide +kernel)
theorem n10178 : Solved ⟨5,0x482412710f,3,0x0⟩ :=
  fork (s:=⟨5,0x482412710f,3,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n10174 : Solved ⟨4,0x2412710f,4,0x1140000010000000000⟩ :=
  fork (s:=⟨4,0x2412710f,4,0x1140000010000000000⟩) (includeChild 40 n10175 (includeChild 66 n10176 (includeChild 68 n10177 (includeChild 72 n10178 (noneLeft _))))) (by decide +kernel)
theorem n10179 : Solved ⟨4,0x2812710f,4,0x1140000000000000000⟩ :=
  smaller 0x3210 0x6542310 3 (by decide +kernel)
theorem n10180 : Solved ⟨4,0x4212710f,4,0x1100000000000000000⟩ :=
  smaller 0x3210 0x5643210 3 (by decide +kernel)
theorem n10181 : Solved ⟨4,0x4412710f,4,0x1000000000000000000⟩ :=
  smaller 0x3210 0x5643210 3 (by decide +kernel)
theorem n10182 : Solved ⟨4,0x4812710f,4,0x0⟩ :=
  smaller 0x3210 0x5643210 3 (by decide +kernel)
theorem n10129 : Solved ⟨3,0x12710f,5,0x1140000011401100000⟩ :=
  fork (s:=⟨3,0x12710f,5,0x1140000011401100000⟩) (includeChild 20 n10130 (includeChild 24 n10172 (includeChild 34 n10173 (includeChild 36 n10174 (includeChild 40 n10179 (includeChild 66 n10180 (includeChild 68 n10181 (includeChild 72 n10182 (noneLeft _))))))))) (by decide +kernel)
theorem n10183 : Solved ⟨3,0x14710f,5,0x1140000011401000000⟩ :=
  smaller 0x210 0x6543120 2 (by decide +kernel)
theorem n10184 : Solved ⟨3,0x18710f,5,0x1140000011400000000⟩ :=
  smaller 0x210 0x6542310 2 (by decide +kernel)
theorem n10185 : Solved ⟨3,0x22710f,5,0x1140000011000000000⟩ :=
  smaller 0x210 0x6453210 2 (by decide +kernel)
theorem n10186 : Solved ⟨3,0x24710f,5,0x1140000010000000000⟩ :=
  smaller 0x210 0x6453210 2 (by decide +kernel)
theorem n10187 : Solved ⟨3,0x28710f,5,0x1140000000000000000⟩ :=
  smaller 0x210 0x6453210 2 (by decide +kernel)
theorem n10188 : Solved ⟨3,0x42710f,5,0x1100000000000000000⟩ :=
  smaller 0x210 0x5643210 2 (by decide +kernel)
theorem n10189 : Solved ⟨3,0x44710f,5,0x1000000000000000000⟩ :=
  smaller 0x210 0x5643210 2 (by decide +kernel)
theorem n10190 : Solved ⟨3,0x48710f,5,0x0⟩ :=
  smaller 0x210 0x5643210 2 (by decide +kernel)
theorem n10128 : Solved ⟨2,0x710f,6,0x1140000011401140000⟩ :=
  fork (s:=⟨2,0x710f,6,0x1140000011401140000⟩) (includeChild 18 n10129 (includeChild 20 n10183 (includeChild 24 n10184 (includeChild 34 n10185 (includeChild 36 n10186 (includeChild 40 n10187 (includeChild 66 n10188 (includeChild 68 n10189 (includeChild 72 n10190 (noneLeft _)))))))))) (by decide +kernel)
theorem n10191 : Solved ⟨2,0x720f,6,0x1120000011201120000⟩ :=
  smaller 0x10 0x6543201 1 (by decide +kernel)
theorem n10192 : Solved ⟨2,0x740f,6,0x1060000010601060000⟩ :=
  smaller 0x10 0x6543120 1 (by decide +kernel)
theorem n10193 : Solved ⟨2,0x780f,6,0x160000001600160000⟩ :=
  smaller 0x10 0x6542310 1 (by decide +kernel)
theorem n10194 : Solved ⟨1,0x11,11,0x1000101160001011601140000⟩ :=
  smaller 0x0 0x6534210 0 (by decide +kernel)
theorem n10195 : Solved ⟨1,0x12,11,0x1000101160001011601100000⟩ :=
  smaller 0x0 0x6534210 0 (by decide +kernel)
theorem n10196 : Solved ⟨1,0x13,10,0x10117011117760111177611101660⟩ :=
  smaller 0x0 0x6534210 0 (by decide +kernel)
theorem n10197 : Solved ⟨1,0x14,11,0x1000101160001011601000000⟩ :=
  smaller 0x0 0x6534210 0 (by decide +kernel)
theorem n10198 : Solved ⟨1,0x15,10,0x101170105175e0105175e05041648⟩ :=
  smaller 0x0 0x6534210 0 (by decide +kernel)
theorem n10199 : Solved ⟨1,0x16,10,0x101170103173e0103173e03021628⟩ :=
  smaller 0x0 0x6534210 0 (by decide +kernel)
theorem n10200 : Solved ⟨1,0x17,9,0x1011717010117160101171601001600⟩ :=
  smaller 0x0 0x6534210 0 (by decide +kernel)
theorem n10201 : Solved ⟨1,0x18,11,0x1000101160001011600000000⟩ :=
  smaller 0x0 0x6542310 0 (by decide +kernel)
theorem n10202 : Solved ⟨1,0x19,10,0x101170015157e0015157e00141468⟩ :=
  smaller 0x0 0x6542310 0 (by decide +kernel)
theorem n10203 : Solved ⟨1,0x1a,10,0x101170013137e0013137e00121268⟩ :=
  smaller 0x0 0x6542310 0 (by decide +kernel)
theorem n10204 : Solved ⟨1,0x1b,9,0x111177001111760011117600101060⟩ :=
  smaller 0x0 0x6542310 0 (by decide +kernel)
theorem n10205 : Solved ⟨1,0x1c,10,0x101170007077e0007077e00060668⟩ :=
  smaller 0x0 0x6543120 0 (by decide +kernel)
theorem n10206 : Solved ⟨1,0x1d,9,0x5055f0005055e0005055e00040448⟩ :=
  smaller 0x0 0x6543120 0 (by decide +kernel)
theorem n10207 : Solved ⟨1,0x1e,9,0x3033f0003033e0003033e00020228⟩ :=
  smaller 0x0 0x6543201 0 (by decide +kernel)
theorem n10208 : Solved ⟨1,0x21,11,0x1000101160001011400000000⟩ :=
  smaller 0x0 0x6453210 0 (by decide +kernel)
theorem n10209 : Solved ⟨1,0x22,11,0x1000101160001011000000000⟩ :=
  smaller 0x0 0x6453210 0 (by decide +kernel)
theorem n10210 : Solved ⟨1,0x23,10,0x10111011717760111111001161660⟩ :=
  smaller 0x0 0x6453210 0 (by decide +kernel)
theorem n10211 : Solved ⟨1,0x24,11,0x1000101160001010000000000⟩ :=
  smaller 0x0 0x6453210 0 (by decide +kernel)
theorem n10212 : Solved ⟨1,0x25,10,0x101050117175e0105050401161648⟩ :=
  smaller 0x0 0x6453210 0 (by decide +kernel)
theorem n10213 : Solved ⟨1,0x26,10,0x101030117173e0103030201161628⟩ :=
  smaller 0x0 0x6453210 0 (by decide +kernel)
theorem n10214 : Solved ⟨1,0x27,9,0x1010101171717160101010017161600⟩ :=
  smaller 0x0 0x6453210 0 (by decide +kernel)
theorem n10215 : Solved ⟨1,0x28,11,0x1000101160001000000000000⟩ :=
  smaller 0x0 0x6453210 0 (by decide +kernel)
theorem n10216 : Solved ⟨1,0x29,10,0x100150117157e0015001401161468⟩ :=
  smaller 0x0 0x6453210 0 (by decide +kernel)
theorem n10217 : Solved ⟨1,0x2a,10,0x100130117137e0013001201161268⟩ :=
  smaller 0x0 0x6453210 0 (by decide +kernel)
theorem n10218 : Solved ⟨1,0x2b,9,0x110011117711760011001011761060⟩ :=
  smaller 0x0 0x6453210 0 (by decide +kernel)
theorem n10219 : Solved ⟨1,0x2c,10,0x100070117077e0007000601160668⟩ :=
  smaller 0x0 0x6453210 0 (by decide +kernel)
theorem n10220 : Solved ⟨1,0x2d,9,0x50005055f055e00050004055e0448⟩ :=
  smaller 0x0 0x6453210 0 (by decide +kernel)
theorem n10221 : Solved ⟨1,0x2e,9,0x30003033f033e00030002033e0228⟩ :=
  smaller 0x0 0x6453210 0 (by decide +kernel)
theorem n10222 : Solved ⟨1,0x30,11,0x1000101160000000000000000⟩ :=
  smaller 0x0 0x6534210 0 (by decide +kernel)
theorem n10223 : Solved ⟨1,0x31,10,0x1150115177e0000011401141668⟩ :=
  smaller 0x0 0x6534210 0 (by decide +kernel)
theorem n10224 : Solved ⟨1,0x32,10,0x1130113177e0000011201121668⟩ :=
  smaller 0x0 0x6534210 0 (by decide +kernel)
theorem n10225 : Solved ⟨1,0x33,9,0x1111111177760000111011107660⟩ :=
  smaller 0x0 0x6534210 0 (by decide +kernel)
theorem n10226 : Solved ⟨1,0x34,10,0x1070107177e0000010601061668⟩ :=
  smaller 0x0 0x6534210 0 (by decide +kernel)
theorem n10227 : Solved ⟨1,0x35,9,0x50505055f5e0000050405045e48⟩ :=
  smaller 0x0 0x6534210 0 (by decide +kernel)
theorem n10228 : Solved ⟨1,0x36,9,0x30303033f3e0000030203023e28⟩ :=
  smaller 0x0 0x6534210 0 (by decide +kernel)
theorem n10229 : Solved ⟨1,0x38,10,0x170017177e0000001600161668⟩ :=
  smaller 0x0 0x6542310 0 (by decide +kernel)
theorem n10230 : Solved ⟨1,0x39,9,0x55005555fe00000054005454e8⟩ :=
  smaller 0x0 0x6542310 0 (by decide +kernel)
theorem n10231 : Solved ⟨1,0x3a,9,0x33003333fe00000032003232e8⟩ :=
  smaller 0x0 0x6542310 0 (by decide +kernel)
theorem n10232 : Solved ⟨1,0x3c,9,0xf000f0ffe0000000e000e0ee8⟩ :=
  smaller 0x0 0x6543120 0 (by decide +kernel)
theorem n10233 : Solved ⟨1,0x41,11,0x1000101140000000000000000⟩ :=
  smaller 0x0 0x5643210 0 (by decide +kernel)
theorem n10234 : Solved ⟨1,0x42,11,0x1000101100000000000000000⟩ :=
  smaller 0x0 0x5643210 0 (by decide +kernel)
theorem n10235 : Solved ⟨1,0x43,10,0x10111011111100001011601161660⟩ :=
  smaller 0x0 0x5643210 0 (by decide +kernel)
theorem n10236 : Solved ⟨1,0x44,11,0x1000101000000000000000000⟩ :=
  smaller 0x0 0x5643210 0 (by decide +kernel)
theorem n10237 : Solved ⟨1,0x45,10,0x10105010505040001011601161648⟩ :=
  smaller 0x0 0x5643210 0 (by decide +kernel)
theorem n10238 : Solved ⟨1,0x46,10,0x10103010303020001011601161628⟩ :=
  smaller 0x0 0x5643210 0 (by decide +kernel)
theorem n10239 : Solved ⟨1,0x47,9,0x1010101010101000117171617161600⟩ :=
  smaller 0x0 0x5643210 0 (by decide +kernel)
theorem n10240 : Solved ⟨1,0x48,11,0x1000100000000000000000000⟩ :=
  smaller 0x0 0x5643210 0 (by decide +kernel)
theorem n10241 : Solved ⟨1,0x49,10,0x10015001500140001011601161468⟩ :=
  smaller 0x0 0x5643210 0 (by decide +kernel)
theorem n10242 : Solved ⟨1,0x4a,10,0x10013001300120001011601161268⟩ :=
  smaller 0x0 0x5643210 0 (by decide +kernel)
theorem n10243 : Solved ⟨1,0x4b,9,0x110011001100100117117611761060⟩ :=
  smaller 0x0 0x5643210 0 (by decide +kernel)
theorem n10244 : Solved ⟨1,0x4c,10,0x10007000700060001011601160668⟩ :=
  smaller 0x0 0x5643210 0 (by decide +kernel)
theorem n10245 : Solved ⟨1,0x4d,9,0x50005000500040117055e055e0448⟩ :=
  smaller 0x0 0x5643210 0 (by decide +kernel)
theorem n10246 : Solved ⟨1,0x4e,9,0x30003000300020117033e033e0228⟩ :=
  smaller 0x0 0x5643210 0 (by decide +kernel)
theorem n10247 : Solved ⟨1,0x50,11,0x1000000000000000000000000⟩ :=
  smaller 0x0 0x5643210 0 (by decide +kernel)
theorem n10248 : Solved ⟨1,0x51,10,0x115000001140001011601141668⟩ :=
  smaller 0x0 0x5643210 0 (by decide +kernel)
theorem n10249 : Solved ⟨1,0x52,10,0x113000001120001011601121668⟩ :=
  smaller 0x0 0x5643210 0 (by decide +kernel)
theorem n10250 : Solved ⟨1,0x53,9,0x1111000011100111177611107660⟩ :=
  smaller 0x0 0x5643210 0 (by decide +kernel)
theorem n10251 : Solved ⟨1,0x54,10,0x107000001060001011601061668⟩ :=
  smaller 0x0 0x5643210 0 (by decide +kernel)
theorem n10252 : Solved ⟨1,0x55,9,0x505000005040105175e05045e48⟩ :=
  smaller 0x0 0x5643210 0 (by decide +kernel)
theorem n10253 : Solved ⟨1,0x56,9,0x303000003020103173e03023e28⟩ :=
  smaller 0x0 0x5643210 0 (by decide +kernel)
theorem n10254 : Solved ⟨1,0x58,10,0x17000000160001011600161668⟩ :=
  smaller 0x0 0x5643210 0 (by decide +kernel)
theorem n10255 : Solved ⟨1,0x59,9,0x55000000540015157e005454e8⟩ :=
  smaller 0x0 0x5643210 0 (by decide +kernel)
theorem n10256 : Solved ⟨1,0x5a,9,0x33000000320013137e003232e8⟩ :=
  smaller 0x0 0x5643210 0 (by decide +kernel)
theorem n10257 : Solved ⟨1,0x5c,9,0xf0000000e0007077e000e0ee8⟩ :=
  smaller 0x0 0x5643210 0 (by decide +kernel)
theorem n10258 : Solved ⟨1,0x60,11,0x0⟩ :=
  smaller 0x0 0x6453210 0 (by decide +kernel)
theorem n10259 : Solved ⟨1,0x61,10,0x101140001011401161668⟩ :=
  smaller 0x0 0x6453210 0 (by decide +kernel)
theorem n10260 : Solved ⟨1,0x62,10,0x101120001011201161668⟩ :=
  smaller 0x0 0x6453210 0 (by decide +kernel)
theorem n10261 : Solved ⟨1,0x63,9,0x11111100111111017767660⟩ :=
  smaller 0x0 0x6453210 0 (by decide +kernel)
theorem n10262 : Solved ⟨1,0x64,10,0x101060001010601161668⟩ :=
  smaller 0x0 0x6453210 0 (by decide +kernel)
theorem n10263 : Solved ⟨1,0x65,9,0x105050401050504175e5e48⟩ :=
  smaller 0x0 0x6453210 0 (by decide +kernel)
theorem n10264 : Solved ⟨1,0x66,9,0x103030201030302173e3e28⟩ :=
  smaller 0x0 0x6453210 0 (by decide +kernel)
theorem n10265 : Solved ⟨1,0x68,10,0x100160001001601161668⟩ :=
  smaller 0x0 0x6453210 0 (by decide +kernel)
theorem n10266 : Solved ⟨1,0x69,9,0x15005400150054157e54e8⟩ :=
  smaller 0x0 0x6453210 0 (by decide +kernel)
theorem n10267 : Solved ⟨1,0x6a,9,0x13003200130032137e32e8⟩ :=
  smaller 0x0 0x6453210 0 (by decide +kernel)
theorem n10268 : Solved ⟨1,0x6c,9,0x7000e0007000e077e0ee8⟩ :=
  smaller 0x0 0x6453210 0 (by decide +kernel)
theorem n10269 : Solved ⟨1,0x70,10,0x1160000011601161668⟩ :=
  smaller 0x0 0x6534210 0 (by decide +kernel)
theorem n10270 : Solved ⟨1,0x71,9,0x15540000155415547ee8⟩ :=
  smaller 0x0 0x6534210 0 (by decide +kernel)
theorem n10271 : Solved ⟨1,0x72,9,0x13320000133213327ee8⟩ :=
  smaller 0x0 0x6534210 0 (by decide +kernel)
theorem n10272 : Solved ⟨1,0x74,9,0x70e0000070e070e7ee8⟩ :=
  smaller 0x0 0x6534210 0 (by decide +kernel)
theorem n10273 : Solved ⟨1,0x78,9,0x7e0000007e007e7ee8⟩ :=
  smaller 0x0 0x6542310 0 (by decide +kernel)
end Prism.Frontier
end
