{- |
Module      : MergeSortSequential
Description : Sequential merge sort for integer lists
Author      : João Rodrigues
-}

{-# INCLUDE "../merge-sort-core.fst" #-}

main : ()
main = print (mergeSort exampleValues)
