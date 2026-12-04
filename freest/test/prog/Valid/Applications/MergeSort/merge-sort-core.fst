{- |
Module      : MergeSortCore
Description : Core functions for sorting integer lists with merge sort
Author      : João Rodrigues
-}

reverseOnto : [Int] -> [Int] -> [Int]
reverseOnto [] ys = ys
reverseOnto (x :: xs) ys = reverseOnto xs (x :: ys)

splitAux : Bool -> [Int] -> [Int] -> [Int] -> ([Int], [Int])
splitAux _ [] left right = (reverseOnto left [], reverseOnto right [])
splitAux takeLeft (x :: xs) left right =
    if takeLeft
    then splitAux False xs (x :: left) right
    else splitAux True xs left (x :: right)

split : [Int] -> ([Int], [Int])
split xs = splitAux True xs [] []

mergeAux : [Int] -> [Int] -> [Int] -> [Int]
mergeAux [] ys acc = reverseOnto acc ys
mergeAux xs [] acc = reverseOnto acc xs
mergeAux (x :: xs) (y :: ys) acc =
    if x <= y
    then mergeAux xs (y :: ys) (x :: acc)
    else mergeAux (x :: xs) ys (y :: acc)

merge : [Int] -> [Int] -> [Int]
merge xs ys = mergeAux xs ys []

mergeSort : [Int] -> [Int]
mergeSort [] = []
mergeSort [x] = [x]
mergeSort xs =
    let (left, right) = split xs in
    merge (mergeSort left) (mergeSort right)

exampleValues : [Int]
exampleValues = [42, 7, 19, 3, 25, 1, 16, 8, 31, 12]
